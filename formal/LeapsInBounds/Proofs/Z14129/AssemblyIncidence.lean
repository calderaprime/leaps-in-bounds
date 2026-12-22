import LeapsInBounds.Proofs.Z14129.AssemblyComp
import LeapsInBounds.Proofs.Z14129.AssemblyCover
open List
@nt (f g:Nat->Nat):∀k:LN,jv f (k.map g)=jv (λx=>f (g x)) k
 |[]=>rfl
 |x::k=>by:f (g x)+jv f (k.map g)=f (g x)+jv (λx=>f (g x)) k;rw[nt f g k]
@us(g:K->K) (k:LN):jx (k.map g)=jv g k:=by rw[<-mq (k.map g),nt]
@n2(f:K->K->K):∀k j:LN,jv (λa=>jv (f a) j) k=jv (λb=>jv (λa=>f a b) k) j
 |[],j=>by iu j with|nil=>rfl|cons b j ih=>show 0=jv (λa=>f a b) []+_;![jv]at ih ⊢;~
 |a::k,j=>by:jv (f a) j+jv (λa=>jv (f a) j) k=_;rw[n2 f k j,<-no];congr 1
@v7(e:K->K->K) (k j:LN):jv (λa=>jv (e a) j) k=jv (λb=>jv (λa=>e a b) k) j:=n2 e k j
@tk(e:K->K->K) (B:K) (k j:LN) (n:∀a∈k,jv (e a) j<=B):jv (λb=>jv (λa=>e a b) k) j<=B*(ln k):=by rw[<-n2 e k j];$h:=ns k (f:=λa=>jv (e a) j) (g:=λ_=>B) n;rw[np,º]at h;\h
@oy(e:K->K->K)(jz:K->K) (B:K) (k j:LN) (n:∀a∈k,jv (e a) j<=B) (A:∀b∈j,jv (λa=>e a b) k=c4 (jz b)):jv (λb=>c4 (jz b)) j<=B*(ln k):=by
 $h:=tk e B k j n;$heq:jv (λb=>jv (λa=>e a b) k) j=jv (λb=>c4 (jz b)) j:=by
  clear h n;iu j with
  |nil=>rfl
  |cons b j ih=>
   :jv (λa=>e a b) k+_=c4 (jz b)+_;rw[A b (by !),ih (λc hc=>A c (by ![hc]))]
 og
@ub(e:K->K->K) (jz:K->K) (k j:LN) (A:∀b∈j,jv (λa=>e a b) k=c4 (jz b)):((∀a∈k,jv (e a) j<=3)->(ln k)=70->jv (λb=>c4 (jz b)) j<=210)&((∀a∈k,jv (e a) j<=2)->(ln k)=70->jv (λb=>c4 (jz b)) j<=140)&((∀a∈k,jv (e a) j<=2)->(ln k)=126->jv (λb=>c4 (jz b)) j<=252):=by
 rf⟨λn bc=>?_,λn bc=>?_,λn bc=>?_⟩
 ·$:=oy e jz 3 k j n A;~
 ·$:=oy e jz 2 k j n A;~
 ·$:=oy e jz 2 k j n A;~
@vx(f:K->K) {k j:LN} (h:Perm k j):jv f k=jv f j:=by iu h with|nil=>rfl|cons a _ ih=>show f a+_=f a+_;rw[ih]|swap a b k=>show f b+(f a+_)=f a+(f b+_);og|trans _ _ ih1 ih2=>og
@xw{k j:LN} (h:Perm k j):jx k=jx j:=by rw[<-mq k,<-mq j];\vx _ h
@lh:∀(p1 p2:LN) (l:S9),A9 (p1++p2) l=A9 p2 (A9 p1 l)
 |[],_,_=>rfl
 |r::p1,p2,l=>by:A9 (r::(p1++p2)) l=_;rw[show C9.ac (r::(p1++p2)) l=C9.ac (p1++p2) (C9.ac [r] l) from ρ];rw[lh p1 p2];rfl
@vb:∀(p1 p2:LN) (l:S8),A8 (p1++p2) l=A8 p2 (A8 p1 l)
 |[],_,_=>rfl
 |r::p1,p2,l=>by:A8 (r::(p1++p2)) l=_;rw[show C8.ac (r::(p1++p2)) l=C8.ac (p1++p2) (C8.ac [r] l) from ρ];rw[vb p1 p2];rfl
@vy(af nb:K)(i:LN) (s:K) (ci:Q) (o bt q ne:K) (m:LN) (ad:K):ad<=(C8.ba af nb i s ci o bt q ne m ad).2.2&(C8.ba af nb i s ci o bt q ne m ad).2.2<=max ad nb:=by
 uf C8.ba;\te 1000000 m _ ad
