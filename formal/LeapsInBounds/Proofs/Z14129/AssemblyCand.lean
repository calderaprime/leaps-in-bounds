import LeapsInBounds.Proofs.Z14129.MacroMod
import LeapsInBounds.Proofs.Z14129.AssemblyFinal
open Nat List CC
pairReg rl px
@v1(m b:K)(l:b<2*m):(2*m-1-b)%2=1-b%2&(2*m-1-b)/2=m-1-b/2:=by~
@n5(n b r:K)(l:b<2^n)(g:r<n):tb (2^n-1-b) r=!tb b r:=by
 iu n generalizing b r with
 |zero=>og
 |succ n ih=>
   $hpow:2^(n+1)=2*2^n:=by rw[½];~
   $hpos:0<2^n:=¼ Δ;rw[hpow]at l ⊢;$E:=v1 (2^n) b l;cs r with
   |zero=>
     so[zn];$hm:b%2<2:=nE b Δ;bq hb1:b%2=1
     · ![hb1]at E ⊢;~
     · $hb0:b%2=0:=by~
       ![hb0]at E ⊢;~
   |succ r=>
     $hb2:b/2<2^n:=(by og:∀m b:K,b<2*m->b/2<m) (2^n) b l;rw[zx,zx,E.2];\ih (b/2) r hb2 Ω
@oa{a b:K}(h:a≠b):eq a b=zf:=by
 cs l:eq a b with
 |false=>rfl |true=>\ab (by qz l) h
@rl:H9=2^ˉ-1:=by zb
@px:H8=2^˙-1:=by zb
@r5(r:K)(g:r<˙):ae r=ka 8 r:=by
 rw[Front9.o3 r Ω];:ka 9 r=ka 8 r;$l:tb r 8=zf:=by ay zj;calc r<˙:=g
   _=2^8:=by dc
 ![ka,l]
pair q9 @sb(d t au up2 r:K)(hd:d<=9)(g:r<ˉ)(hu:up2<2^ˉ):tb (C9.br t ((C9.fw d&&& (be eq au 511§H9§(1<<<(au+1))-1))&&&(H9-up2))) r=ze↔ae r=d&(au=511\/r<=au)&tb up2 r=zf&∀j,j<8->tb t j=ze->¬(tb r j=ze&tb r (j+1)=zf):=by
 rw[Front9.os t _ r g];co
 · uu ⟨A,o⟩;rw[zg,zg]at A;so[µ]at A;.⟨⟨B,c⟩,f⟩:=A;rf⟨?_,?_,?_,o⟩
   · rw[Front9.mo d r hd g]at B;so[zp]at B;rw[Front9.o3 r g];\B
   · bq p:au=511
     · left;\p
     · right;$C:eq au 511=zf:=oa p;rw[C]at c;so[²]at c;rw[one_shiftLeft,zm]at c;so[zp]at c;~
   · rw[rl]at f;rw[n5 ˉ up2 r hu g]at f;cs l:tb up2 r with
     |false=>rfl |true=>![l]at f
 · uu ⟨k,c,f,o⟩;rf⟨?_,o⟩;rw[zg,zg];so[µ];rf⟨⟨?_,?_⟩,?_⟩
   · rw[Front9.mo d r hd g];$hpto:ka 9 r=d:=by rw[<-Front9.o3 r g];\k
     ![hpto]
   · rc c with rfl|c
     · ![Front9.lv r g]
     · bq p:au=511
       · sb p;![Front9.lv r g]
       · $C:eq au 511=zf:=oa p;rw[C];so[²];rw[one_shiftLeft,zm];so[zp];~
   · rw[rl,n5 ˉ up2 r hu g,f];rfl
#print axioms q9
