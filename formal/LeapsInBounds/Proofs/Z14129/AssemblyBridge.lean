import LeapsInBounds.Proofs.Z14129.AssemblySubset
open Nat List
@cx(y:K):tb (2*y) 0=zf:=by ![zn]
@cm(y j:K):tb (2*y) (j+1)=tb y j:=by
 rw[zx];$h:2*y/2=y:=by~
 rw[h]
@op(y:K):tb (2*y+1) 0=ze:=by ![zn]
@pg(y j:K):tb (2*y+1) (j+1)=tb y j:=by
 rw[zx];$h:(2*y+1)/2=y:=by~
 rw[h]
@fg{x y:K}(h0:tb x 0=zf) (hs:∀j,tb x (j+1)=tb y j):x=2*y:=by
 ay eq_of_testBit_eq;,j;cs j with
 |zero=>rw[h0,cx] |succ j=>rw[hs j,cm]
@qt:∀c:K,c≠0->∃r,c^^^(c&&&(c-1))=2^r&c=(c&&&(c-1))+2^r&tb c r=ze&tb (c&&&(c-1)) r=zf&(∀j,j<r->tb c j=zf)&∀j,j≠r->tb (c&&&(c-1)) j=tb c j:=by
 ,c;induction c using Nat.strongRecOn with
 |_ c ih=>
  ,u;bq hodd:c%2=1
  · .⟨m,rfl⟩:∃m,c=2*m+1:=⟨c/2,by og⟩;$a7:(2*m+1)&&&((2*m+1)-1)=2*m:=by
     $μ:(2*m+1)-1=2*m:=by~
     rw[μ];ay fg
     · rw[zg,op,cx];rfl
     · ,j;rw[zg,pg,cm,Bool.and_self]
    rf⟨0,?_,?_,?_,?_,?_,?_⟩
    · rw[a7];ay eq_of_testBit_eq;,j;cs j with
      |zero=>
        rw[zh,op,cx];!
      |succ j=>
        rw[zh,pg,cm];rw[show tb ((2:K)^0) (j+1)=zf from by ![n4]];cs tb m j<;>rfl
    · rw[a7]
    · \op m
    · rw[a7];\cx m
    · ,j hj;~
    · ,j hj;rw[a7];cs j with
      |zero=>\ab rfl hj |succ j=>rw[cm,pg]
  · .⟨m,rfl,hm⟩:∃m,c=2*m&m≠0:=⟨c/2,by og,by og⟩;.⟨r,D,hadd,hbit,d1,hlow,d2⟩:=ih m Ω hm;$a7:(2*m)&&&((2*m)-1)=2*(m&&&(m-1)):=by
     ay fg
     · rw[zg,cx];rfl
     · ,j;rw[zg,cm,zx,zg];$hdiv:(2*m-1)/2=m-1:=by~
       rw[hdiv]
    rf⟨r+1,?_,?_,?_,?_,?_,?_⟩
    · $hxor:(2*m)^^^((2*m)&&&((2*m)-1))=2*(m^^^(m&&&(m-1))):=by
       rw[a7];ay fg
       · rw[zh,cx,cx];rfl
       · ,j;rw[zh,cm,cm,zh]
      rw[hxor,D,½];~
    · rw[a7,½];~
    · rw[cm];\hbit
    · rw[a7,cm];\d1
    · ,j hj;cs j with
      |zero=>\cx m |succ j=>rw[cm];\hlow j Ω
    · ,j hj;rw[a7];cs j with
      |zero=>rw[cx,cx]
      |succ j=>
        rw[cm,cm];\d2 j Ω
@uq{c:K}(u:c≠0):let r:=log2 (c^^^(c&&&(c-1)));c&&&(c-1)<c&c=(c&&&(c-1))+2^r&tb c r=ze&tb (c&&&(c-1)) r=zf&(∀j,j<r->tb c j=zf)&(∀j,j≠r->tb (c&&&(c-1)) j=tb c j):=by
 .⟨r,D,hadd,hbit,d1,hlow,d2⟩:=qt c u;$hr:log2 (c^^^(c&&&(c-1)))=r:=by rw[D];\log2_two_pow
 so[];rw[hr];rf⟨?_,hadd,hbit,d1,hlow,d2⟩;$hpos:0<2^r:=kZ r;~
@wl(e:K)(b:S9):B9 (e+1) 0 b=(0,ze,b.y):=by uf C9.aa;!
@wd(e:K)(b:S8):B8 (e+1) 0 b=(0,ze,b.y):=by uf C8.aa;!
@yf(e:K)(b:S9) (a0:b.j=[]) (p:(blt (C9.cb b.n) b.c|| (b.d&&blt 10 (C9.ca b.n)))=ze):E9 (e+1) b=(0,ze,b.y):=by uf C9.ar;rw[a0];![p]
@wj(e:K)(b:S8) (a0:b.j=[]) (p:(blt (C8.cb b.n) b.c|| (b.d&&blt 10 (C8.ca b.n)))=ze):E8 (e+1) b=(0,ze,b.y):=by uf C8.ar;rw[a0];![p]
@tt{α}[DecidableEq α]:∀{k l:L α},k.Nodup->l.Nodup->(∀x,x∈k↔x∈l)->Perm k l:=by ,k;iu k with
|nil=>
   intro l _ _ h;bq hy:l=[]
   · sb hy;\Perm.nil
   · .⟨y,l,rfl⟩:=exists_cons_of_ne_nil hy;$:=(h y).2 (by !);!at this
|cons a k ih=>
   ,l B C h;.⟨s,t,rfl⟩:=append_of_mem ((h a).1 (by !));$ha:a∉k:=by $:=nodup_cons.1 B;\this.1
   $hst:(s++t).Nodup:=by $h1:=(nodup_append.1 C);$h2:=(nodup_cons.1 h1.2.1);rw[nodup_append];rf⟨h1.1,h2.2,λx o y hy hxy=>?_⟩;\h1.2.2 x o y (by ![hy]) hxy
   $γ:∀x,x∈k↔x∈s++t:=by
     ,x;co
     · ,o;$A:=(h x).1 (by ![o]);so[mem_append,zs]at A ⊢;rc A with E|rfl|F
       · \zc E
       · \ab o ha
       · \zd F
     · ,o;$A:x∈s++a::t:=by
         so[mem_append,zs]at o ⊢;rc o with E|F
         · \zc E
         · \zd (zd F)
       $:=(h x).2 A;so[zs]at this;rc this with rfl|F
       · ef;$h1:=(nodup_append.1 C);$h2:=(nodup_cons.1 h1.2.1);so[mem_append]at o;rc o with E|F
         · \h1.2.2 x E x (by !) ρ
         · \h2.1 F
       · \F
   ex Perm.trans (Perm.cons a (ih (nodup_cons.1 B).2 hst γ)) (perm_middle.symm)
@xz{α}[DecidableEq α](f:α->K) {k l:L α} (B:k.Nodup) (C:l.Nodup) (h:∀x,x∈k↔x∈l):kb f k=kb f l:=vq f (tt B C h)
