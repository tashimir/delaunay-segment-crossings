// Delaunay cells met by a fixed segment.
#include <CGAL/version.h>
#include <CGAL/number_utils.h>
#if AMBIENT_DIM==2
#include <CGAL/Exact_predicates_exact_constructions_kernel.h>
#include <CGAL/Delaunay_triangulation_2.h>
using K=CGAL::Exact_predicates_exact_constructions_kernel; using DT=CGAL::Delaunay_triangulation_2<K>; using H=DT::Face_handle;
#elif AMBIENT_DIM==3
#include <CGAL/Exact_predicates_exact_constructions_kernel.h>
#include <CGAL/Delaunay_triangulation_3.h>
using K=CGAL::Exact_predicates_exact_constructions_kernel; using DT=CGAL::Delaunay_triangulation_3<K>; using H=DT::Cell_handle;
#else
#include <CGAL/Epeck_d.h>
#include <CGAL/Delaunay_triangulation.h>
using K=CGAL::Epeck_d<CGAL::Dynamic_dimension_tag>; using DT=CGAL::Delaunay_triangulation<K>; using H=DT::Full_cell_handle;
#endif
#include <gmpxx.h>
#include <array>
#include <vector>
#include <map>
#include <set>
#include <iostream>
#include <stdexcept>
#include <algorithm>
#include <iterator>
#include <cmath>
#include <string>
using Q=mpq_class;
int d;
using V=std::vector<double>;
using R=std::vector<Q>;
using I=std::vector<int>;
using Point=DT::Point;
Point point(const V& v){
#if AMBIENT_DIM==2
 return Point(v[0],v[1]);
#elif AMBIENT_DIM==3
 return Point(v[0],v[1],v[2]);
#else
 return Point(v.begin(),v.end());
#endif
}
V coordinates(const Point& p){
 V v;for(int j=0;j<d;++j) {
#if AMBIENT_DIM==2 || AMBIENT_DIM==3
 v.push_back(CGAL::to_double(p.cartesian(j)));
#else
 v.push_back(CGAL::to_double(p[j]));
#endif
 }return v;
}
int dim(const DT& t){
#if AMBIENT_DIM==2 || AMBIENT_DIM==3
 return t.dimension();
#else
 return t.current_dimension();
#endif
}
template<class F> void finite(DT& t,F f){
#if AMBIENT_DIM==2
 for(auto x=t.finite_faces_begin();x!=t.finite_faces_end();++x) f(H(x));
#elif AMBIENT_DIM==3
 for(auto x=t.finite_cells_begin();x!=t.finite_cells_end();++x) f(H(x));
#else
 for(auto x=t.finite_full_cells_begin();x!=t.finite_full_cells_end();++x) f(x.base());
#endif
}
struct Interval {Q lo=0,hi=1; bool closed=true,inner=false; I touch;};
Interval clip(const std::vector<V>& p,const I& vs,const R& a,const R& b){
 std::vector<R> m(d+1,R(d+3));
 for(int j=0;j<=d;++j){
  for(int i=0;i<=d;++i) m[j][i]= j==d?Q(1):Q(p.at(vs[i])[j]);
  m[j][d+1]= j==d?Q(1):a[j];
  m[j][d+2]= j==d?Q(0):Q(b[j]-a[j]);
 }
 for(int j=0;j<=d;++j){
  int k=j;while(k<=d&&m[k][j]==0)++k;
  if(k>d)throw std::runtime_error("singular finite cell");
  std::swap(m[k],m[j]);Q z=m[j][j];
  for(int i=j;i<=d+2;++i)m[j][i]/=z;
  for(k=0;k<=d;++k)if(k!=j){
   z=m[k][j];if(z!=0)for(int i=j;i<=d+2;++i)m[k][i]-=z*m[j][i];
  }
 }
 Interval r;
 for(int j=0;j<=d;++j){
  const Q& u=m[j][d+1]; const Q& v=m[j][d+2];
  if(v>0){Q t=-u/v; if(t>r.lo)r.lo=t;}
  else if(v<0){Q t=-u/v; if(t<r.hi)r.hi=t;}
  else if(u<0){r.closed=false;return r;}
 }
 if(r.lo>r.hi){r.closed=false;return r;}
 r.inner=r.lo<r.hi;
 const Q mid=(r.lo+r.hi)/2;
 for(int j=0;j<=d;++j){
  const Q& u=m[j][d+1];const Q& v=m[j][d+2];
  if(u+mid*v<=0)r.inner=false;
  if(u+r.lo*v==0||u+r.hi*v==0)r.touch.push_back(j);
 }
 return r;
}
bool approx_identical(const R& in,V& p){for(const Q& x:in){double y=x.get_d();if(!std::isfinite(y)||Q(y)!=x)return false;p.push_back(y);}return true;}
int main(int argc,char** argv)try{
 int n,q; if(!(std::cin>>d>>n>>q)||d<2||n<d+1||q<1||q>1000||(AMBIENT_DIM>0&&AMBIENT_DIM!=d)||(AMBIENT_DIM==0&&d<4))throw std::runtime_error("invalid header");
 std::vector<V> p(n,V(d)); std::vector<Point> points;points.reserve(n);std::map<V,int> ids;
 for(int i=0;i<n;++i){for(double& x:p[i]){if(!(std::cin>>x)||!std::isfinite(x))throw std::runtime_error("bad coordinate");} if(!ids.emplace(p[i],i).second)throw std::runtime_error("duplicate site");points.push_back(point(p[i]));}
#if AMBIENT_DIM==2 || AMBIENT_DIM==3
 DT tr;
#else
 DT tr(d);
#endif
 tr.insert(points.begin(),points.end());
 if(dim(tr)!=d||tr.number_of_vertices()!=static_cast<std::size_t>(n))throw std::runtime_error("wrong triangulation dimension or site count");
 auto indices=[&](const H& h){I v;for(int j=0;j<=d;++j)v.push_back(ids.at(coordinates(h->vertex(j)->point())));return v;};
 std::cout<<"CGAL "<<CGAL_VERSION_STR<<"\n"<<std::flush;
 for(int i=0;i<q;++i){
  std::string name,s;R a(d),b(d);std::cin>>name;
  for(auto* v:{&a,&b})for(Q& x:*v){if(!(std::cin>>s)||x.set_str(s,10))throw std::runtime_error("bad rational endpoint");x.canonicalize();}
  if(a==b)throw std::runtime_error("zero-length query");
  std::set<I> seen;
  struct Hit{Q l,r; I ids;};std::vector<Hit> hits;
  std::vector<H> todo;std::set<const void*> enqueued;bool scan=argc>1&&std::string(argv[1])=="--scan";
  std::string method=scan?"scan":"walk";
  auto queue=[&](H h){if(h!=H()&&!tr.is_infinite(h)&&enqueued.insert(&*h).second)todo.push_back(h);};
  auto count=[&](I v,Interval x){if(x.inner){std::sort(v.begin(),v.end());if(seen.insert(v).second)hits.push_back({x.lo,x.hi,v});}};
  V aa,bb;
  if(!scan&&approx_identical(a,aa)&&approx_identical(b,bb)){
#if AMBIENT_DIM==2
    auto it=tr.line_walk(point(aa),point(bb));if(it!=0){auto first=it;do{queue(H(it));++it;}while(it!=first);} method="line_walk_with_adjacency";
#elif AMBIENT_DIM==3
    auto it=tr.segment_traverser_cells_begin(point(aa),point(bb));auto end=tr.segment_traverser_cells_end();
    for(;it!=end;++it)queue(H(it));method="segment_iterator_with_adjacency";
#else
    queue(tr.locate(point(aa)));queue(tr.locate(point(bb)));
    if(todo.empty()){
#ifdef WALK_FROM_HULL
      std::vector<H> hull;
      tr.incident_full_cells(tr.infinite_vertex(),std::back_inserter(hull));
      for(auto f:hull)queue(f->neighbor(f->index(tr.infinite_vertex())));
      method="hull_seed_walk";
#else
      scan=true;method="scan_outside";
#endif
    }
#endif
#if AMBIENT_DIM==2 || AMBIENT_DIM==3
    queue(tr.locate(point(aa)));queue(tr.locate(point(bb)));
    if(todo.empty()){scan=true;method="scan_no_finite_start";}
#endif
  }else if(!scan){scan=true;method="scan_nonbinary_endpoint";}
  if(scan)finite(tr,[&](H h){auto v=indices(h);count(v,clip(p,v,a,b));});
  else for(std::size_t j=0;j<todo.size();++j){
   auto h=todo[j];auto v=indices(h);auto x=clip(p,v,a,b);
   if(!x.closed)continue;
   count(v,x);
   for(int k:x.touch)queue(h->neighbor(k));
  }
  std::sort(hits.begin(),hits.end(),[](const Hit& x,const Hit& y){return x.l<y.l;});
  std::cout<<"QUERY "<<name<<" "<<method<<" "<<hits.size()<<" "<<todo.size()<<"\n";
  for(const auto& h:hits){std::cout<<"HIT "<<name<<" "<<h.l<<" "<<h.r; for(int v:h.ids)std::cout<<" "<<v;std::cout<<"\n";}std::cout<<std::flush;
 }
 if(argc>1&&std::string(argv[1])=="--dump")finite(tr,[&](H h){auto v=indices(h);std::cout<<"CELL";for(int i:v)std::cout<<" "<<i;std::cout<<"\n";});
#if AMBIENT_DIM==2
 std::cout<<"FINITE "<<tr.number_of_faces()<<"\n";
#elif AMBIENT_DIM==3
 std::cout<<"FINITE "<<tr.number_of_finite_cells()<<"\n";
#else
 std::cout<<"FINITE "<<tr.number_of_finite_full_cells()<<"\n";
#endif
 return 0;
}catch(const std::exception& e){std::cerr<<"ERROR "<<e.what()<<"\n";return 1;}
