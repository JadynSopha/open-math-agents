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
struct Node{
 Node *l=nullptr,*r=nullptr,*p=nullptr;
 int id,f,b,sz=1;
 unsigned pri=rng();
 bool rev=false;
 W sum=0;
 Node(int x):id(x),f(x),b(x){}
 void flip(){rev=!rev;swap(l,r);swap(f,b);sum=-sum;}
 void push(){if(rev){rev=false;if(l)l->flip();if(r)r->flip();}}
 void fix(){
 sz=1;sum=0;f=b=id;
 if(l){sz+=l->sz;f=l->f;sum+=l->sum+edge(l->b,id);l->p=this;}
 if(r){sz+=r->sz;b=r->b;sum+=r->sum+edge(id,r->f);r->p=this;}
 p=nullptr;
 }
 void down(){if(p)p->down();push();}
 int pos(){down();int s=l?l->sz:0;for(Node*x=this;x->p;x=x->p)if(x==x->p->r)s+=x->p->sz-x->sz;return s;}
};
using N=Node*;
N merge(N a,N b){
 if(!a)return b;if(!b)return a;
 if(a->pri>b->pri){a->push();a->r=merge(a->r,b);a->fix();return a;}
 b->push();b->l=merge(a,b->l);b->fix();return b;
}
pair<N,N> split(N x,int k){
 if(!x)return {nullptr,nullptr};
 x->push();int s=x->l?x->l->sz:0;
 if(s>=k){auto [a,b]=split(x->l,k);x->l=b;x->fix();return {a,x};}
 auto [a,b]=split(x->r,k-s-1);x->r=a;x->fix();return {x,b};
}
int at(N x,int k){
 while(x){x->push();int s=x->l?x->l->sz:0;if(k==s)return x->id;if(k<s)x=x->l;else{k-=s+1;x=x->r;}}
 abort();
}
vector<V> adj;
vector<N> nd;
N root;
V flips;
void rotateAt(int k){
 assert(k>=1&&k<root->sz-1);
 auto [a,b]=split(root,k);b->flip();root=merge(a,b);flips.push_back(k);
}
void grow(int n){
 flips.clear();
 for(int i=0;;i++){
 int v=root->b;
 if(D%d(n,v)==0)break;
 if(i>5000){cerr<<"stuck "<<n<<endl;exit(1);}
 if(i%2==0){
 int best=0;
 for(int x:adj[n]){
 int j=nd[x]->pos();if(j>0&&D%d(v,at(root,j-1))==0){best=j;break;}
 }
 if(best){rotateAt(best);break;}
 }
 auto&e=adj[v];
 int j=nd[e[rng()%e.size()]]->pos()+1;
 if(j<root->sz-1)rotateAt(j);
 }
 for(int v:adj[n])adj[v].push_back(n);
 root=merge(root,nd[n]=new Node(n));
}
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

int main(int argc,char**argv){
 table(small,1,16,16,0,B,2000000,0);
 table(med,17,42,17,42,L,9500000,M);
 table(large,43,69,43,69,L,11000000,M);
 struct T{I w;V const*v;};vector<T> opts;
 for(auto& [r,a]:large)opts.push_back({weight(a,L),&a});

 for(int i=1;i<=4;i++)fillBlock(i);
 int end=atoi(argv[1]);Walk w(451,600,451,D);
 adj=w.e;adj.resize(end+1);nd.resize(end+1);
 for(int x:w.a)root=merge(root,nd[x]=new Node(x));
 V ds;
 for(int i=1;i<=end*2;i++)if(D%i==0)ds.push_back(i);
 for(int i:ds)for(int j:ds){
 if(i+j>2*end)break;
 if(j-i>=902&&(i+j)%2==0&&(i+j)>1200&&(D/i)%j==0)adj[(i+j)/2].push_back((j-i)/2);
 }
 cerr<<"ready"<<endl;
 for(int n=600;n<=end;n++){
 if(n>600)grow(n);
 W z0=root->sum;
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
 if(n==600)out(combine(a,w.a));else out(combine(a,flips));
 found=true;break;
 }
 if(!found){cerr<<"no sum "<<n<<" "<<z<<endl;return 1;}
 if(n%10000==0)cerr<<"at "<<n<<endl;
 }
 ofstream f("tables.txt");
 for(int i=1;i<=4;i++)for(auto &[r,a]:blocks[i]){
 f<<i<<" "<<r;for(int x:a)f<<" "<<x;f<<"\n";}
 return 0;
}
