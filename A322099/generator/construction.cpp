#include<bits/stdc++.h>
using namespace std;
using I=long long;
using V=vector<int>;
const I B=720720,L=144403552893600,M=L/B;
mt19937 rng(236687);
I d(I a,I b){return a*a-b*b;}
I weight(V const&a,I m){
 I s=0;
 for(int i=1;i<a.size();i++){I t=d(a[i-1],a[i]);assert(t&&m%t==0);s+=m/t;}
 return s;
}
struct Walk{
 int l,h;I m; V a,idx; vector<V> e;
 bool build(){
 if(a.size()==h-l+1)return true;
 V z;for(int i:e[a.back()])if(idx[i]<0)z.push_back(i);
 shuffle(z.begin(),z.end(),rng);
 vector<pair<int,int>> order;
 for(int i:z){int c=0;for(int j:e[i])c+=idx[j]<0;order.emplace_back(c,i);}
 stable_sort(order.begin(),order.end(),[](auto a,auto b){return a.first<b.first;});
 for(auto [c,i]:order){idx[i]=a.size();a.push_back(i);if(build())return true;idx[i]=-1;a.pop_back();}
 return false;
 }
 Walk(int x,int y,int start,__int128 u):l(x),h(y),m(u),a{start},idx(y+1,-1),e(y+1){
 for(int i=l;i<=h;i++)for(int j=l;j<=h;j++)if(i!=j&&u%d(i,j)==0)e[i].push_back(j);
 idx[start]=0; if(!build()){cerr<<"no walk "<<l<<" "<<h<<endl;exit(2);}
 }
 void flip(int p){reverse(a.begin()+p,a.end());for(int i=p;i<a.size();i++)idx[a[i]]=i;}
 int rotate(){
 auto&v=e[a.back()];for(int i=0;i<80;i++){
 int t=idx[v[rng()%v.size()]]+1;if(t>=a.size()-1)continue;
 flip(t);return t;
 }return -1;
 }
};
using Dict=unordered_map<I,V>;
Dict small,med,large;
void table(Dict&t,int x,int y,int start,int goal,I m,int n,I mod){
 Walk w(x,y,start,m);
 for(int k=0;k<n;k++){
 w.rotate();
 if(goal&&w.a.back()!=goal)continue;
 I z=weight(w.a,m);I key=mod?(z%mod+mod)%mod:z;
 if(!t.count(key))t.emplace(key,w.a);
 }
 cerr<<x<<" to "<<y<<" -> "<<t.size()<<endl;
}
V combine(V lo,V const& hi){lo.insert(lo.end(),hi.begin(),hi.end());return lo;}
void out(V const& a){for(auto i:a)cout<<i<<" ";cout<<"\n";}
using W=__int128;
const W scales[]={L,(W)L*7770,(W)L*7770*1763,(W)L*7770*1763*2491,(W)L*7770*1763*2491*3599};
const W D=scales[4];
W edge(int a,int b){I t=d(a,b);assert(t&&D%t==0);return D/t;}
W score(const V&a){W z=0;for(int i=1;i<a.size();i++)z+=edge(a[i-1],a[i]);return z;}
int stops[]={69,150,250,350,450},starts[]={0,71,154,254,352,451};
vector<V> adj;
Dict blocks[5];
void fillBlock(int i){
 int l=stops[i-1]+1,h=stops[i],m=scales[i]/scales[i-1];
 Walk w(l,h,starts[i],scales[i]);
 auto& t=blocks[i];
 for(int j=1;t.size()<m;j++){
 w.rotate();
 if(w.a.back()==h){
 I r=score(w.a)/(D/scales[i])%m;
 t.emplace((r+m)%m,w.a);
 }
 if(j%20000000==0){cerr<<i<<" "<<j<<" "<<t.size()<<" of "<<m<<endl;if(j>80000000)exit(1);}
 }
 cerr<<"filled "<<i<<endl;
}

const int MAX=20000;
vector<pair<int,int>> pairs0;
int mate[MAX],usedMark[MAX],valid[MAX],runid,place[MAX];
V order1;
void bridges(int n){
 adj.resize(n+1);
 for(int i=451;i<=n;i++)for(I j=451;j<i;j++)if(D%(i*i-j*j)==0){adj[i].push_back(j);adj[j].push_back(i);}
 for(auto &a:adj)shuffle(a.begin(),a.end(),rng);
 ifstream f("pairs");int x,y;while(f>>x>>y)pairs0.emplace_back(x,y);
 assert(pairs0.size()==1050);
}
bool connect(int m,W& z){
 ++runid;
 int cnt=m-2940-450+420+1050;
 for(int i=451;i<=m-2940;i++)mate[i]=i,valid[i]=runid;
 for(int i=m-2519;i<=m-2100;i++)mate[i]=i,valid[i]=runid;
 for(auto [x,y]:pairs0)mate[m-x]=m-y,valid[m-x]=runid;
 order1.clear();
 auto add=[&](int x){place[x]=order1.size();order1.push_back(x);usedMark[x]=runid;};
 add(451);
 int rotations=0;
 while(order1.size()<cnt){
 int u=mate[order1.back()],v=0;
 auto&a=adj[u];
 for(int j=0,p=rng()%a.size();j<a.size();j++,p=(p+1==a.size()?0:p+1)){
 int x=a[p];if(valid[x]==runid&&usedMark[x]!=runid){v=x;break;}}
 if(v){add(v);continue;}
 if(++rotations>2500)return false;
 // Reorder A B C as A C B while preserving every path orientation.
 int s=order1.size();
 for(int attempt=0;attempt<600;attempt++){
 int y=a[rng()%a.size()];if(usedMark[y]!=runid)continue;
 int i=place[y];if(i==0||i>=s-1)continue;
 auto&b=adj[mate[order1[i-1]]];
 int j=-1;
 for(int t=0,p=rng()%b.size();t<b.size();t++,p=(p+1==b.size()?0:p+1)){
 int x=b[p];if(usedMark[x]==runid&&place[x]>i){j=place[x];break;}}
 if(j<0)continue;
 rotate(order1.begin()+i,order1.begin()+j,order1.end());
 for(int l=i;l<s;l++)place[order1[l]]=l;
 break;
 }
 }
 z=0;
 for(int i=1;i<cnt;i++)z+=edge(mate[order1[i-1]],order1[i]);
 return true;
}

int main(int argc,char**argv){
 table(small,1,16,16,0,B,2000000,0);
 table(med,17,42,17,42,L,9500000,M);
 table(large,43,69,43,69,L,11000000,M);
 struct T{I w;V const*v;};vector<T> opts;
 for(auto& [r,a]:large)opts.push_back({weight(a,L),&a});

 for(int i=1;i<=4;i++)fillBlock(i);

 int low=atoi(argv[1]),high=atoi(argv[2]);
 bridges(high);
 for(int n=low;n<=high;n++){
 W z0;
 int tries=0;
 while(!connect(n,z0)){if(++tries>20){cerr<<"stuck "<<n<<endl;return 1;}}
  V codes;
 for(int i=4;i>=1;i--){
 z0+=edge(stops[i],starts[i+1]);
 I m=scales[i]/scales[i-1],r=(-(z0/(D/scales[i]))%m+m)%m;
 z0+=score(blocks[i].at(r));
 assert(z0%(D/scales[i-1])==0);
 codes.push_back(r);
 }
 I z=z0/(D/L)+L/d(69,71)+L/d(16,17)+L/d(42,43);
 bool found=false;
 for(int k=0;k<opts.size();k++){
 auto& [v,p]=opts[k];
 auto it=med.find((-(z+v)%M+M)%M);if(it==med.end())continue;
 I r=(z+v+weight(it->second,L))/M;
 if(!small.count(r))continue;
 V a=small[r];reverse(a.begin(),a.end());
 a=combine(combine(a,it->second),*p);
 assert(score(a)+z0+edge(69,71)==0);
 cout<<n<<" ";for(int i:codes)cout<<i<<" ";
 out(combine(a,order1));
 found=true;break;
 }
 if(!found){cerr<<"no sum "<<n<<" "<<z<<endl;return 1;}
 if(n%100==0)cerr<<"at "<<n<<endl;
 }
 ofstream f("blocks.txt");
 for(int i=1;i<=4;i++)for(auto &[r,a]:blocks[i]){
 f<<i<<" "<<r;for(int x:a)f<<" "<<x;f<<"\n";}
 return 0;
}
