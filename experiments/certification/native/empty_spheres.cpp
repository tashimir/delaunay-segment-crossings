// Empty circumspheres of the simplices met by a fixed segment.
#include <CGAL/Gmpq.h>
#include <CGAL/Interval_nt.h>
#include <CGAL/number_utils.h>
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cmath>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <vector>
using Q=mpq_class;
using V=std::array<double,100>;
using ID=std::vector<int>;
using IA=CGAL::Interval_nt<true>;
int d;
std::vector<V> p;
std::vector<int> perm;
long long pruned=0, filtered=0, exact=0;
struct Box{V lo{},hi{};int a,b,left=-1,right=-1;};
std::vector<Box> kd;
int build(int a,int b) {
  Box s; s.a=a;s.b=b; s.lo=s.hi=p[perm[a]];
  for(int i=a+1;i<b;i++) for(int j=0;j<d;j++){auto x=p[perm[i]][j];s.lo[j]=std::min(s.lo[j],x);s.hi[j]=std::max(s.hi[j],x);}
  int idx=kd.size();kd.push_back(s);
  if(b-a<=24)return idx;
  int j=0; for(int k=1;k<d;k++)if(s.hi[k]-s.lo[k]>s.hi[j]-s.lo[j])j=k;
  int m=a+(b-a)/2;
  std::nth_element(perm.begin()+a,perm.begin()+m,perm.begin()+b,[&](int x,int y){return p[x][j]<p[y][j] || (p[x][j]==p[y][j] && x<y);});
  int l=build(a,m),r=build(m,b);kd[idx].left=l;kd[idx].right=r;return idx;
}
std::pair<std::vector<Q>,Q> center(const ID& v) {
  using Z=mpz_class;
  Z common=1,aux;
  std::vector<std::vector<Q>> qr(d+1,std::vector<Q>(d));
  for(int i=0;i<=d;i++)for(int j=0;j<d;j++){
    Q& z=qr[i][j]; z=Q(p.at(v[i])[j]);
    mpz_lcm(common.get_mpz_t(),common.get_mpz_t(),z.get_den_mpz_t());
  }
  std::vector<std::vector<Z>> x(d+1,std::vector<Z>(d));
  for(int i=0;i<=d;i++)for(int j=0;j<d;j++){
    Q& z=qr[i][j];
    mpz_divexact(aux.get_mpz_t(),common.get_mpz_t(),z.get_den_mpz_t());
    x[i][j]=aux*z.get_num();
  }
  std::vector<std::vector<Z>> a(d,std::vector<Z>(d+1));
  for(int i=0;i<d;i++)for(int j=0;j<d;j++){
    a[i][j]=2*(x[i+1][j]-x[0][j]);
    a[i][d]+=x[i+1][j]*x[i+1][j]-x[0][j]*x[0][j];
  }
  const auto original=a;
  Z prev=1,pivot,w,t;
  for(int i=0;i<d;i++){
    int r=i;while(r<d&&a[r][i]==0)++r;
    if(r==d)throw std::runtime_error("SINGULAR");
    if(r!=i) a[i].swap(a[r]);
    pivot=a[i][i];
    for(int k=i+1;k<d;k++){
      w=a[k][i];
      for(int j=i+1;j<=d;j++){
        mpz_mul(t.get_mpz_t(),pivot.get_mpz_t(),a[k][j].get_mpz_t());
        mpz_submul(t.get_mpz_t(),w.get_mpz_t(),a[i][j].get_mpz_t());
        if(!mpz_divisible_p(t.get_mpz_t(),prev.get_mpz_t()))throw std::runtime_error("INEXACT_BAREISS_DIVISION");
        mpz_divexact(a[k][j].get_mpz_t(),t.get_mpz_t(),prev.get_mpz_t());
      }
      a[k][i]=0;
    }
    prev=pivot;
  }
  std::vector<Q> c(d);
  for(int i=d-1;i>=0;i--){
    Q z(a[i][d]);for(int j=i+1;j<d;j++)z-=Q(a[i][j])*c[j];
    c[i]=z/Q(a[i][i]);
  }
  for(int i=0;i<d;i++){
    Q residual(-original[i][d]);
    for(int j=0;j<d;j++)residual+=Q(original[i][j])*c[j];
    if(residual!=0)throw std::runtime_error("NONZERO_EXACT_RESIDUAL");
  }
  Q r=0;for(int j=0;j<d;j++){c[j]/=Q(common);Q z=c[j]-qr[0][j];r+=z*z;}
  return {c,r};
}
IA enclosure(const Q& x){return IA(CGAL::to_interval(CGAL::Gmpq(x.get_mpq_t())));}
IA sq(const IA& x){return CGAL::square(x);}
int check(int i,const ID& v,const std::vector<Q>& c,const Q& r,const std::vector<IA>& ic,const IA& ir) {
  const Box& b=kd[i];
  IA bound(0);for(int j=0;j<d;j++){
    if(ic[j].sup()<b.lo[j])bound+=sq(IA(b.lo[j])-ic[j]);
    else if(ic[j].inf()>b.hi[j])bound+=sq(ic[j]-IA(b.hi[j]));
  }
  if(bound.inf()>ir.sup()){++pruned;return 0;}
  if(b.left>=0){int s=check(b.left,v,c,r,ic,ir);return s?s:check(b.right,v,c,r,ic,ir);}
  for(int k=b.a;k<b.b;k++){
    int id=perm[k]; if(std::binary_search(v.begin(),v.end(),id))continue;
    IA f(0);for(int j=0;j<d;j++)f+=sq(IA(p[id][j])-ic[j]);
    if(f.inf()>ir.sup()){++filtered; continue;}
    if(f.sup()<ir.inf())return id+1;
    ++exact;Q g=0;for(int j=0;j<d;j++){Q x=Q(p[id][j])-c[j];g+=x*x;}
    if(g<r)return id+1;
    if(g==r)return -(id+1);
  }
  return 0;
}
int check_support(int i,const std::vector<Q>& c,const std::vector<IA>& f) {
  const Box& b=kd[i]; IA lb(f[0]);
  for(int j=0;j<d;j++)lb+=f[j+1]*IA(b.lo[j],b.hi[j]);
  if(lb.inf()>=0){++pruned;return 0;}
  if(b.left>=0){int z=check_support(b.left,c,f);return z?z:check_support(b.right,c,f);}
  for(int k=b.a;k<b.b;++k) {
    int id=perm[k];IA t(f[0]);for(int j=0;j<d;j++)t+=f[j+1]*IA(p[id][j]);
    if(t.inf()>=0){++filtered;continue;}
    if(t.sup()<0)return id+1;
    ++exact;Q a(c[0]);for(int j=0;j<d;j++)a+=c[j+1]*Q(p[id][j]);
    if(a<0)return id+1;
  }return 0;
}
int main(int argc,char**argv) {
  try{
    if(argc!=3&&argc!=4)throw std::runtime_error("expected original input, trace file and optional support forms file");
    std::ifstream orig(argv[1]),trace(argv[2]);int n,m;if(!(orig>>d>>n>>m)||d<2||d>100||n<=d)throw std::runtime_error("bad input header");
    p.resize(n);for(auto& v:p)for(int j=0;j<d;j++)if(!(orig>>v[j])||!std::isfinite(v[j]))throw std::runtime_error("invalid site");
    if(!trace)throw std::runtime_error("no trace");
    std::set<ID> cells;std::string row;
    while(std::getline(trace,row)){
      if(row.rfind("HIT ",0)!=0)continue;
      std::istringstream z(row);std::string name,lo,hi,tag;z>>tag>>name>>lo>>hi; ID v(d+1);
      for(auto& id:v)if(!(z>>id)||id<0||id>=n)throw std::runtime_error("invalid cell id");
      if(z>>tag)throw std::runtime_error("unexpected extra cell data");
      std::sort(v.begin(),v.end());if(std::adjacent_find(v.begin(),v.end())!=v.end())throw std::runtime_error("duplicate cell id");cells.insert(v);
    }
    if(cells.empty()&&argc!=4)throw std::runtime_error("no cells; needs separate empty-intersection certificate");
    perm.resize(n); std::iota(perm.begin(),perm.end(),0);build(0,n);
    for(const auto& v: cells){
      auto [c,r]=center(v);std::vector<IA> ic;for(const auto& x:c)ic.push_back(enclosure(x));
      int k=check(0,v,c,r,ic,enclosure(r));
      if(k){std::cerr<<(k<0?"COSPHERICAL":"NOT_EMPTY")<<" witness="<<abs(k)-1<<" cell=";for(int id:v)std::cerr<<id<<',';std::cerr<<"\n";return 2;}
    }
    int supporters=0;
    if(argc==4) {
      std::ifstream forms(argv[3]);if(!forms)throw std::runtime_error("missing support forms");
      std::string ident,val;
      while(forms>>ident) {
        std::vector<Q> c;std::vector<IA> f;for(int j=0;j<=d;j++){
          if(!(forms>>val))throw std::runtime_error("invalid support forms");
          Q x(val);x.canonicalize();c.push_back(x);f.push_back(enclosure(x));
        }
        int id=check_support(0,c,f);if(id){std::cerr<<"INVALID_HULL_SUPPORT "<<ident<<" witness="<<id-1<<'\n';return 4;}
        ++supporters;
      }
    }
    std::cout<<"SUPPORTS "<<supporters<<'\n';
    std::cout<<"PASS cells="<<cells.size()<<" nodes_pruned="<<pruned<<" filtered_sites="<<filtered<<" exact_sites="<<exact<<"\n";return 0;
  }catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 3;}
}
