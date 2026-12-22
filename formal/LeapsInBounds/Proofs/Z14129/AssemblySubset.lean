import LeapsInBounds.Proofs.Z14129.AssemblyIncidence
open List
def kb{α}(f:α->K):L α->K
 |[]=>0 |x::e=>f x+kb f e
@qw{α}(f:α->K):∀e i:L α,kb f (e++i)=kb f e+kb f i
 |[],_=>by ![kb]
 |x::e,i=>by:f x+kb f (e++i)=(f x+kb f e)+kb f i;rw[qw f e i];~
@n3{α β}(f:β->K)(g:α->β):∀e:L α,kb f (e.map g)=kb (λx=>f (g x)) e
 |[]=>rfl
 |x::e=>by:f (g x)+kb f (e.map g)=f (g x)+kb (λx=>f (g x)) e;rw[n3 f g e]
@sl{α}(f g:α->K):∀e:L α,kb (λx=>f x+g x) e=kb f e+kb g e
 |[]=>rfl
 |x::e=>by:f x+g x+kb (λx=>f x+g x) e=(f x+kb f e)+(g x+kb g e);rw[sl f g e];~
@m4{α}{f g:α->K}:∀e:L α,(∀x∈e,f x=g x)->kb f e=kb g e
 |[],_=>rfl
 |x::e,h=>by
  :f x+kb f e=g x+kb g e;rw[h x (by !),m4 e (λy hy=>h y (by ![hy]))]
@pm{α}{f g:α->K}:∀e:L α,(∀x∈e,f x<=g x)->kb f e<=kb g e
 |[],_=>³ 0 |x::e,h=>Nat.add_le_add (h x (by !)) (pm e (λy hy=>h y (by ![hy])))
@oc{α}(c:K):∀e:L α,kb (λ_=>c) e=(ln e)*c
 |[]=>by ![kb]
 |_::e=>by:c+kb (λ_=>c) e=((ln e)+1)*c;rw[oc c e,»,¡];~
@o6{α β}(f:α->β->K):∀e:L α,∀i:L β,kb (λa=>kb (f a) i) e=kb (λb=>kb (λa=>f a b) e) i
 |[],i=>by
  iu i with
  |nil=>rfl |cons b i ih=>show 0=kb (λa=>f a b) []+_;![kb]at ih ⊢;~
 |a::e,i=>by:kb (f a) i+kb (λa=>kb (f a) i) e=_;rw[o6 f e i,<-sl];congr 1
@vq{α}(f:α->K){e i:L α} (h:Perm e i):kb f e=kb f i:=by
 iu h with
 |nil=>rfl |cons a _ ih=>show f a+_=f a+_;rw[ih] |swap a b e=>show f b+(f a+_)=f a+(f b+_);~ |trans _ _ ih1 ih2=>og
@pa(f:K->K):∀e:LN,jv f e=kb f e
 |[]=>rfl
 |x::e=>by:f x+jv f e=f x+kb f e;rw[pa f e]
@t7(f:K->K):∀e:LN,jv f e=(e.map f).foldr (·+·) 0
 |[]=>rfl
 |x::e=>by:f x+jv f e=f x+(e.map f).foldr (·+·) 0;rw[t7 f e]
def lr:K->K->K
 |0,0=>1|0,_+1=>0|_+1,0=>1 |n+1,k+1=>lr n k+lr n (k+1)
@qy:∀n,lr n 0=1
 |0=>rfl |_+1=>rfl
@sx(n:K)(hn:n<=9):lr n 4=c4 n:=by
 $h:n=0\/n=1\/n=2\/n=3\/n=4\/n=5\/n=6\/n=7\/n=8\/n=9:=by~
 rc h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>rfl
def kn:K->LN->L LN
 |0,_=>[[]] |_+1,[]=>[] |k+1,x::e=>(kn k e).map (x::·)++kn (k+1) e
@nn:∀(k:K) (A:LN),ln (kn k A)=lr (ln A) k
 |0,A=>by ![kn,qy]
 |_+1,[]=>rfl
 |k+1,x::e=>by:ln ((kn k e).map (x::·)++kn (k+1) e)=_;rw[nB,nA,nn k e,nn (k+1) e];rfl
@ye(A:LN) (h:(ln A)=8):ln (kn 4 A)=70:=by rw[nn,h];rfl
@yk(A:LN) (h:(ln A)=9):ln (kn 4 A)=126:=by rw[nn,h];rfl
§lb(a s:LN):K:=if a.all (λx=>s.contains x) then 1 else 0
§kf(A s:LN):K:=ln (A.filter (λx=>s.contains x))
@pz(A s:LN):kf A s<=(ln A):=length_filter_le _ A
@qx(x:K)(a s:LN):lb (x::a) s=if s.contains x then lb a s else 0:=by:(if (s.contains x&&a.all (λx=>s.contains x)) then 1 else 0)=if s.contains x then lb a s else 0;cs j:s.contains x<;>cs ha:a.all (λx=>s.contains x)<;>uf lb<;>rw[ha]<;>dc
@ow:∀(k:K) (A s:LN),kb (λa=>lb a s) (kn k A)=lr (kf A s) k
 |0,A,s=>by ![kn,kb,lb,qy]
 |_+1,[],s=>rfl
 |k+1,x::e,s=>by
  :kb (λa=>lb a s) ((kn k e).map (x::·)++kn (k+1) e)=_;rw[qw,n3,ow (k+1) e s];bq j:s.contains x
  · $C:kf (x::e) s=kf e s+1:=by
     uf kf;rw[filter_cons_of_pos (p:=λy=>s.contains y) j];!
    rw[C];$E:kb (λa=>lb (x::a) s) (kn k e)=lr (kf e s) k:=by
     rw[<-ow k e s];\m4 _ (λa _=>by rw[qx,mV j])
    rw[E];:lr (kf e s) k+lr (kf e s) (k+1)=lr (kf e s+1) (k+1);rfl
  · $C:kf (x::e) s=kf e s:=by
     uf kf;rw[filter_cons_of_neg (p:=λy=>s.contains y) j]
    rw[C];$E:kb (λa=>lb (x::a) s) (kn k e)=0:=by
     $h0:kb (λa=>lb (x::a) s) (kn k e)=kb (λ_=>0) (kn k e):=m4 _ (λa _=>by rw[qx,mU j]);rw[h0,oc];!
    rw[E];!
@tz(A s:LN)(h:(ln A)<=9):kb (λa=>lb a s) (kn 4 A)=c4 (kf A s):=by rw[ow,sx _ (nlt (pz A s) h)]
@pq{f g:K->K}:∀e:LN,(∀x∈e,f x=g x)->jv f e=jv g e
 |[],_=>rfl
 |x::e,h=>by
  :f x+jv f e=g x+jv g e;rw[h x (by !),pq e (λy hy=>h y (by ![hy]))]
@t6(m:K)(ds:LN) (h:∀d∈ds,m<=d):jv (λd=>d-m) ds+m*(ln ds)=jx ds:=by
 $heq:jv (λd=>(d-m)+m) ds=jx ds:=by rw[<-mq];\pq ds (λd hd=>Nat.sub_add_cancel (h d hd))
 rw[no,np]at heq;rw[show m*(ln ds)=(ln ds)*m from º _ _];~
@uy{α}(f:α->K):∀e:L α,kb f e=(e.map f).foldr (·+·) 0
 |[]=>rfl
 |x::e=>by:f x+kb f e=f x+(e.map f).foldr (·+·) 0;rw[uy f e]
@pj:∀(A s:LN),kf A s=kb (λr=>if s.contains r then 1 else 0) A
 |[],_=>rfl
 |x::e,s=>by
  bq j:s.contains x
  · $C:kf (x::e) s=kf e s+1:=by
     uf kf;rw[filter_cons_of_pos (p:=λy=>s.contains y) j];!
    rw[C,pj e s];:_=(if s.contains x then 1 else 0)+_;rw[mV j];~
  · $C:kf (x::e) s=kf e s:=by
     uf kf;rw[filter_cons_of_neg (p:=λy=>s.contains y) j]
    rw[C,pj e s];:_=(if s.contains x then 1 else 0)+_;rw[mU j];!
