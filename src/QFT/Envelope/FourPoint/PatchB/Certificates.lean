import QFT.Envelope.FourPoint.Base
import QFT.Envelope.FourPoint.SymmetricPatchA
import QFT.Envelope.FourPoint.OuterDomain
import QFT.Envelope.FourPoint.NegRealOrthant

open scoped ComplexConjugate Topology BigOperators Matrix
open Geometry Filter Complex Matrix

namespace QFT

abbrev ZQ := ℤ × ℤ
abbrev ZQ2 := ZQ × ZQ
abbrev ZQ4 := ZQ2 × ZQ2 × ZQ2 × ZQ2
abbrev ZV4 := ZQ × ZQ × ZQ × ZQ

def qpos (a : ZQ) : Bool := 0 < a.2
def qle (a b : ZQ) : Bool := a.1 * b.2 ≤ b.1 * a.2
def qlt (a b : ZQ) : Bool := a.1 * b.2 < b.1 * a.2
def qeq (a b : ZQ) : Bool := a.1 * b.2 == b.1 * a.2
def qadd (a b : ZQ) : ZQ := (a.1 * b.2 + b.1 * a.2, a.2 * b.2)
def qsub (a b : ZQ) : ZQ := (a.1 * b.2 - b.1 * a.2, a.2 * b.2)
def qmul (a b : ZQ) : ZQ := (a.1 * b.1, a.2 * b.2)
def qneg (a : ZQ) : ZQ := (-a.1, a.2)
def qabs (a : ZQ) : ZQ := (if a.1 < 0 then -a.1 else a.1, a.2)
def qmax (a b : ZQ) : ZQ := if qle a b then b else a
def qsq (a : ZQ) : ZQ := qmul a a
def qpow5 (a : ZQ) : ZQ :=
  let a2 := qmul a a
  qmul a (qmul a2 a2)

def zqAdd (a b : ZQ2) : ZQ2 := (qadd a.1 b.1, qadd a.2 b.2)
def zqSub (a b : ZQ2) : ZQ2 := (qsub a.1 b.1, qsub a.2 b.2)
def zqNeg (a : ZQ2) : ZQ2 := (qneg a.1, qneg a.2)
def zqScale (s : ZQ) (a : ZQ2) : ZQ2 := (qmul s a.1, qmul s a.2)
def zqMul (a b : ZQ2) : ZQ2 :=
  (qsub (qmul a.1 b.1) (qmul a.2 b.2), qadd (qmul a.1 b.2) (qmul a.2 b.1))
def zqEq (a b : ZQ2) : Bool := qeq a.1 b.1 && qeq a.2 b.2
def zqNormSq (a : ZQ2) : ZQ := qadd (qsq a.1) (qsq a.2)
def zqL1 (a : ZQ2) : ZQ := qadd (qabs a.1) (qabs a.2)

def expT4Z (z : ZQ2) : ZQ2 :=
  let z2 := zqMul z z
  let z3 := zqMul z2 z
  let z4 := zqMul z3 z
  zqAdd ((1, 1), (0, 1))
    (zqAdd z (zqAdd (zqScale (1, 2) z2) (zqAdd (zqScale (1, 6) z3) (zqScale (1, 24) z4))))

def lLeftZ (c00 c01 c10 c11 : ZQ2) (v : ZQ4) : ZQ4 :=
  let (v0, v1, v2, v3) := v
  let x00 := zqAdd v0 v3
  let x01 := zqSub v1 (zqMul v2 ((0, 1), (1, 1)))
  let x10 := zqAdd v1 (zqMul v2 ((0, 1), (1, 1)))
  let x11 := zqSub v0 v3
  let y00 := zqAdd (zqMul c00 x00) (zqMul c01 x10)
  let y01 := zqAdd (zqMul c00 x01) (zqMul c01 x11)
  let y10 := zqAdd (zqMul c10 x00) (zqMul c11 x10)
  let y11 := zqAdd (zqMul c10 x01) (zqMul c11 x11)
  (zqScale (1, 2) (zqAdd y00 y11), zqScale (1, 2) (zqAdd y01 y10),
   zqMul ((0, 1), (1, 2)) (zqSub y01 y10), zqScale (1, 2) (zqSub y00 y11))

def imNegZ (v : ZQ4) : ZV4 := (qneg v.1.2, qneg v.2.1.2, qneg v.2.2.1.2, qneg v.2.2.2.2)

def zVecRawZ (sgn : ℤ) (g t : ZQ2) : Fin 4 → ZQ4
  | 0 => (zqScale (sgn, 1) t, ((0, 1), (0, 1)), g, ((0, 1), (0, 1)))
  | 1 => (((0, 1), (0, 1)), g, ((0, 1), (0, 1)), ((0, 1), (0, 1)))
  | 2 => (((0, 1), (0, 1)), zqNeg g, ((0, 1), (0, 1)), ((0, 1), (0, 1)))
  | 3 => (zqScale (sgn, 1) t, ((0, 1), (0, 1)), zqNeg g, ((0, 1), (0, 1)))

def mk4 (a b c d : Fin 4) : Fin 4 → Fin 4
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

def perm12Fn : Fin 12 → Fin 4 → Fin 4
  | 0 => mk4 0 1 2 3
  | 1 => mk4 0 1 3 2
  | 2 => mk4 0 2 1 3
  | 3 => mk4 0 2 3 1
  | 4 => mk4 0 3 1 2
  | 5 => mk4 0 3 2 1
  | 6 => mk4 1 0 2 3
  | 7 => mk4 1 2 0 3
  | 8 => mk4 1 3 0 2
  | 9 => mk4 2 0 1 3
  | 10 => mk4 2 1 0 3
  | 11 => mk4 3 0 1 2

def zq4Sub (a b : ZQ4) : ZQ4 :=
  (zqSub a.1 b.1, zqSub a.2.1 b.2.1, zqSub a.2.2.1 b.2.2.1, zqSub a.2.2.2 b.2.2.2)

def zq4MulPh (ph : ZQ2) (v : ZQ4) : ZQ4 :=
  (zqMul ph v.1, zqMul ph v.2.1, zqMul ph v.2.2.1, zqMul ph v.2.2.2)

def zDiffZ (sgn : ℤ) (pidx : Fin 12) (g t : ZQ2) (j : Fin 3) : ZQ4 :=
  let p := perm12Fn pidx
  let raw := zVecRawZ sgn g t
  let j1 : Fin 4 := ⟨j.val, by omega⟩
  let j2 : Fin 4 := ⟨j.val + 1, by omega⟩
  zq4Sub (raw (p j1)) (raw (p j2))

structure M7CertZ where
  (x0 x1 y0 y1 : ZQ)
  (uc : ZQ2)
  (r_q : ZQ)
  (sgn : ℤ)
  (permIdx : Fin 12)
  (c00 c01 c10 c11 : ZQ2)
  (sg st w0 w1 dg dt : ZQ2)
  (m_p0 m_p1 m_dp0 m_dp1 dw0 dw1 m_w0 m_w1 ew0 ew1 : ZQ)
  (sg_re st_re sg_mag st_mag res_g res_t ddg ddt eg et : ZQ)
  (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : ZQ)
  (ey00 ey01 ey02 ey03 eyB0 eyB1 eyB2 eyB3 : ZQ)

def m7_eb_Z : ZQ2 := ((94609, 100000), (32392, 100000))
def m7_eps_eb_Z : ZQ := (1, 10000)

def m7_checkPos (c : M7CertZ) : Bool :=
  qpos c.x0 && qpos c.x1 && qpos c.y0 && qpos c.y1 &&
  qpos c.uc.1 && qpos c.uc.2 && qpos c.r_q &&
  qpos c.c00.1 && qpos c.c00.2 && qpos c.c01.1 && qpos c.c01.2 &&
  qpos c.c10.1 && qpos c.c10.2 && qpos c.c11.1 && qpos c.c11.2 &&
  qpos c.sg.1 && qpos c.sg.2 && qpos c.st.1 && qpos c.st.2 &&
  qpos c.w0.1 && qpos c.w0.2 && qpos c.w1.1 && qpos c.w1.2 &&
  qpos c.dg.1 && qpos c.dg.2 && qpos c.dt.1 && qpos c.dt.2 &&
  qpos c.m_p0 && qpos c.m_p1 && qpos c.m_dp0 && qpos c.m_dp1 &&
  qpos c.dw0 && qpos c.dw1 && qpos c.m_w0 && qpos c.m_w1 && qpos c.ew0 && qpos c.ew1 &&
  qpos c.sg_re && qpos c.st_re && qpos c.sg_mag && qpos c.st_mag &&
  qpos c.res_g && qpos c.res_t && qpos c.ddg && qpos c.ddt && qpos c.eg && qpos c.et &&
  qpos c.a00 && qpos c.a01 && qpos c.a02 && qpos c.a03 &&
  qpos c.a10 && qpos c.a11 && qpos c.a12 && qpos c.a13 &&
  qpos c.a20 && qpos c.a21 && qpos c.a22 && qpos c.a23 &&
  qpos c.a30 && qpos c.a31 && qpos c.a32 && qpos c.a33 &&
  qpos c.ey00 && qpos c.ey01 && qpos c.ey02 && qpos c.ey03 &&
  qpos c.eyB0 && qpos c.eyB1 && qpos c.eyB2 && qpos c.eyB3 &&
  (c.sgn == 1 || c.sgn == -1) &&
  qle c.x0 c.x1 && qle c.y0 c.y1 && qlt (0, 1) c.r_q &&
  qle (0, 1) c.m_p0 && qle c.m_p0 (1, 1) && qle (0, 1) c.m_p1 && qle c.m_p1 (1, 1) &&
  qle (0, 1) c.m_dp0 && qle (0, 1) c.m_dp1 && qle (0, 1) c.dw0 && qle (0, 1) c.dw1 &&
  qle (0, 1) c.m_w0 && qle (0, 1) c.m_w1 && qle (0, 1) c.ew0 && qle (0, 1) c.ew1 &&
  qlt (0, 1) c.sg.1 && qlt (0, 1) c.st.1 && qlt (0, 1) c.sg_re && qlt (0, 1) c.st_re &&
  qlt (0, 1) c.sg_mag && qlt (0, 1) c.st_mag &&
  qle (0, 1) c.res_g && qle (0, 1) c.res_t && qle (0, 1) c.ddg && qle (0, 1) c.ddt &&
  qle (0, 1) c.eg && qle (0, 1) c.et &&
  qle (0, 1) c.a00 && qle (0, 1) c.a01 && qle (0, 1) c.a02 && qle (0, 1) c.a03 &&
  qle (0, 1) c.a10 && qle (0, 1) c.a11 && qle (0, 1) c.a12 && qle (0, 1) c.a13 &&
  qle (0, 1) c.a20 && qle (0, 1) c.a21 && qle (0, 1) c.a22 && qle (0, 1) c.a23 &&
  qle (0, 1) c.a30 && qle (0, 1) c.a31 && qle (0, 1) c.a32 && qle (0, 1) c.a33 &&
  qle (0, 1) c.ey00 && qle (0, 1) c.ey01 && qle (0, 1) c.ey02 && qle (0, 1) c.ey03 &&
  qle (0, 1) c.eyB0 && qle (0, 1) c.eyB1 && qle (0, 1) c.eyB2 && qle (0, 1) c.eyB3

def m7_checkAlg (c : M7CertZ) : Bool :=
  let dx_abs := qmax (qabs (qsub c.x0 c.uc.1)) (qabs (qsub c.x1 c.uc.1))
  let dy_abs := qmax (qabs (qsub c.y0 c.uc.2)) (qabs (qsub c.y1 c.uc.2))
  let r_sq := qadd (qsq dx_abs) (qsq dy_abs)
  let r_q_sq := qsq c.r_q
  let p0 := zqAdd (zqMul ((17, 100), (3, 100)) c.uc) (zqMul ((9, 200), (0, 1)) (zqMul c.uc c.uc))
  let p1 := zqAdd (zqMul ((-23, 100), (3, 100)) c.uc) (zqMul ((9, 200), (0, 1)) (zqMul c.uc c.uc))
  let dp0 := zqAdd ((17, 100), (3, 100)) (zqScale (2, 1) (zqMul ((9, 200), (0, 1)) c.uc))
  let dp1 := zqAdd ((-23, 100), (3, 100)) (zqScale (2, 1) (zqMul ((9, 200), (0, 1)) c.uc))
  let B0 := qadd (qmul c.m_dp0 c.r_q) (qmul (9, 200) r_q_sq)
  let B1 := qadd (qmul c.m_dp1 c.r_q) (qmul (9, 200) r_q_sq)
  let dexp0 := qmul (1, 100) (qpow5 c.m_p0)
  let dexp1 := qmul (1, 100) (qpow5 c.m_p1)
  let E0 := qadd c.m_w0 (qadd c.dw0 dexp0)
  let E1 := qadd c.m_w1 (qadd c.dw1 dexp1)
  let ew0_lhs := qadd (qmul (qadd c.dw0 dexp0) (qadd (1, 1) (qmul c.m_dp0 c.r_q)))
                      (qmul E0 (qadd (qmul (9, 200) r_q_sq) (qmul (3, 4) (qsq B0))))
  let ew1_lhs := qadd (qmul (qadd c.dw1 dexp1) (qadd (1, 1) (qmul c.m_dp1 c.r_q)))
                      (qmul E1 (qadd (qmul (9, 200) r_q_sq) (qmul (3, 4) (qsq B1))))
  let mw0lin := qmul c.m_w0 (qmul c.m_dp0 c.r_q)
  let mw1lin := qmul c.m_w1 (qmul c.m_dp1 c.r_q)
  let re_g_lb := qsub (qneg c.w1.1) (qadd mw1lin c.ew1)
  let diff_q := zqSub (zqScale (1, 2) c.w1) c.w0
  let err_diff := qadd (qmul (1, 2) c.ew1) c.ew0
  let m_difflin := qadd (qmul (1, 2) mw1lin) mw0lin
  let re_t_lb := qsub diff_q.1 (qadd m_difflin err_diff)
  let dg_num := zqScale (-1, 4) (zqMul c.w1 dp1)
  let dt_num := zqMul ((0, 1), (1, 1)) (zqSub (zqScale (1, 2) (zqMul c.w1 dp1)) (zqMul c.w0 dp0))
  let dsg_den := qadd c.sg_re c.sg.1
  let dsg_num := qadd c.res_g (qadd mw1lin c.ew1)
  let dst_den := qadd c.st_re c.st.1
  let dst_num := qadd c.res_t (qadd m_difflin err_diff)
  qle r_sq r_q_sq &&
  zqEq (zqSub (zqMul c.c00 c.c11) (zqMul c.c01 c.c10)) ((1, 1), (0, 1)) &&
  qle (zqNormSq p0) (qsq c.m_p0) && qle (zqNormSq p1) (qsq c.m_p1) &&
  qle (zqNormSq dp0) (qsq c.m_dp0) && qle (zqNormSq dp1) (qsq c.m_dp1) &&
  qle B0 (1, 1) && qle B1 (1, 1) &&
  qle (zqNormSq (zqSub (zqNeg (expT4Z p0)) c.w0)) (qsq c.dw0) &&
  qle (zqNormSq (zqSub (zqNeg (expT4Z p1)) c.w1)) (qsq c.dw1) &&
  qle (zqNormSq c.w0) (qsq c.m_w0) && qle (zqNormSq c.w1) (qsq c.m_w1) &&
  qle ew0_lhs c.ew0 && qle ew1_lhs c.ew1 &&
  qlt (0, 1) re_g_lb && qle (qsq c.sg_re) re_g_lb &&
  qlt (0, 1) re_t_lb && qle (qsq c.st_re) re_t_lb &&
  qle (qsq c.sg_mag) (zqNormSq c.sg) && qle (qsq c.st_mag) (zqNormSq c.st) &&
  qle (zqNormSq (zqSub (zqNeg c.w1) (zqMul c.sg c.sg))) (qsq c.res_g) &&
  qle (zqNormSq (zqSub diff_q (zqMul c.st c.st))) (qsq c.res_t) &&
  qle (zqNormSq (zqSub dg_num (zqMul c.sg c.dg))) (qsq c.ddg) &&
  qle (zqNormSq (zqSub dt_num (zqMul (zqScale (2, 1) c.st) c.dt))) (qsq c.ddt) &&
  qle (qadd (qmul (qadd (qmul (1, 4) (qadd c.res_g c.ew1)) (qmul c.ddg c.r_q)) (qsq dsg_den))
            (qmul (1, 4) (qsq dsg_num)))
      (qmul (qmul c.eg c.sg_mag) (qsq dsg_den)) &&
  qle (qadd (qmul (qadd (qmul (1, 2) (qadd c.res_t err_diff)) (qmul c.ddt c.r_q)) (qsq dst_den))
            (qmul (1, 2) (qsq dst_num)))
      (qmul (qmul c.et c.st_mag) (qsq dst_den))

def m7_checkA (c : M7CertZ) : Bool :=
  let e0 : ZQ4 := (((1, 1), (0, 1)), ((0, 1), (0, 1)), ((0, 1), (0, 1)), ((0, 1), (0, 1)))
  let e1 : ZQ4 := (((0, 1), (0, 1)), ((1, 1), (0, 1)), ((0, 1), (0, 1)), ((0, 1), (0, 1)))
  let e2 : ZQ4 := (((0, 1), (0, 1)), ((0, 1), (0, 1)), ((1, 1), (0, 1)), ((0, 1), (0, 1)))
  let e3 : ZQ4 := (((0, 1), (0, 1)), ((0, 1), (0, 1)), ((0, 1), (0, 1)), ((1, 1), (0, 1)))
  let chkCol (e : ZQ4) (a0 a1 a2 a3 : ZQ) : Bool :=
    let vr := lLeftZ c.c00 c.c01 c.c10 c.c11 e
    let vi := lLeftZ c.c00 c.c01 c.c10 c.c11 (zq4MulPh ((0, 1), (1, 1)) e)
    qle (qadd (qsq vr.1.2) (qsq vi.1.2)) (qsq a0) &&
    qle (qadd (qsq vr.2.1.2) (qsq vi.2.1.2)) (qsq a1) &&
    qle (qadd (qsq vr.2.2.1.2) (qsq vi.2.2.1.2)) (qsq a2) &&
    qle (qadd (qsq vr.2.2.2.2) (qsq vi.2.2.2.2)) (qsq a3)
  chkCol e0 c.a00 c.a10 c.a20 c.a30 &&
  chkCol e1 c.a01 c.a11 c.a21 c.a31 &&
  chkCol e2 c.a02 c.a12 c.a22 c.a32 &&
  chkCol e3 c.a03 c.a13 c.a23 c.a33

def m7_checkErrY (c : M7CertZ) (eps_ph : ZQ) (ey : ZV4) : Bool :=
  let gam := zqScale (1, 2) c.sg
  let tau := zqMul ((0, 1), (1, 1)) c.st
  let l1Bound (j : Fin 3) (get : ZQ4 → ZQ2) : ZQ :=
    let dc := zDiffZ c.sgn c.permIdx gam tau j
    let ddc := zDiffZ c.sgn c.permIdx c.dg c.dt j
    qadd (zqL1 (get dc)) (qmul c.r_q (zqL1 (get ddc)))
  let maxL1 (get : ZQ4 → ZQ2) : ZQ :=
    qmax (l1Bound 0 get) (qmax (l1Bound 1 get) (l1Bound 2 get))
  let d0 := qadd (qmul (2, 1) c.et) (qmul eps_ph (maxL1 (fun v => v.1)))
  let d1 := qadd (qmul (2, 1) c.eg) (qmul eps_ph (maxL1 (fun v => v.2.1)))
  let d2 := qadd (qmul (2, 1) c.eg) (qmul eps_ph (maxL1 (fun v => v.2.2.1)))
  let d3 := qmul eps_ph (maxL1 (fun v => v.2.2.2))
  let sumRow (a0 a1 a2 a3 : ZQ) : ZQ :=
    qadd (qadd (qmul a0 d0) (qmul a1 d1)) (qadd (qmul a2 d2) (qmul a3 d3))
  qle (sumRow c.a00 c.a01 c.a02 c.a03) ey.1 &&
  qle (sumRow c.a10 c.a11 c.a12 c.a13) ey.2.1 &&
  qle (sumRow c.a20 c.a21 c.a22 c.a23) ey.2.2.1 &&
  qle (sumRow c.a30 c.a31 c.a32 c.a33) ey.2.2.2

def m7_cornerConeZ (yb vx vy ey : ZV4) (dx dy : ZQ) : Bool :=
  let y0 := qadd yb.1 (qadd (qmul dx vx.1) (qmul dy vy.1))
  let y1 := qadd yb.2.1 (qadd (qmul dx vx.2.1) (qmul dy vy.2.1))
  let y2 := qadd yb.2.2.1 (qadd (qmul dx vx.2.2.1) (qmul dy vy.2.2.1))
  let y3 := qadd yb.2.2.2 (qadd (qmul dx vx.2.2.2) (qmul dy vy.2.2.2))
  qlt ey.1 y0 &&
  qlt (qadd (qadd (qsq (qadd (qabs y1) ey.2.1)) (qsq (qadd (qabs y2) ey.2.2.1)))
            (qsq (qadd (qabs y3) ey.2.2.2)))
      (qsq (qsub y0 ey.1))

def m7_checkCorners (c : M7CertZ) (ph : ZQ2) (ey : ZV4) : Bool :=
  let gam := zqScale (1, 2) c.sg
  let tau := zqMul ((0, 1), (1, 1)) c.st
  let dx_lo := qsub c.x0 c.uc.1
  let dx_hi := qsub c.x1 c.uc.1
  let dy_lo := qsub c.y0 c.uc.2
  let dy_hi := qsub c.y1 c.uc.2
  let chkJ (j : Fin 3) : Bool :=
    let dc := zDiffZ c.sgn c.permIdx gam tau j
    let ddc := zDiffZ c.sgn c.permIdx c.dg c.dt j
    let yb := imNegZ (lLeftZ c.c00 c.c01 c.c10 c.c11 (zq4MulPh ph dc))
    let vx := imNegZ (lLeftZ c.c00 c.c01 c.c10 c.c11 (zq4MulPh ph ddc))
    let vy := imNegZ (lLeftZ c.c00 c.c01 c.c10 c.c11 (zq4MulPh (zqMul ((0, 1), (1, 1)) ph) ddc))
    m7_cornerConeZ yb vx vy ey dx_lo dy_lo &&
    m7_cornerConeZ yb vx vy ey dx_lo dy_hi &&
    m7_cornerConeZ yb vx vy ey dx_hi dy_lo &&
    m7_cornerConeZ yb vx vy ey dx_hi dy_hi
  chkJ 0 && chkJ 1 && chkJ 2

def m7_checkCertZ (c : M7CertZ) (checkTB : Bool) : Bool :=
  let ey0 : ZV4 := (c.ey00, c.ey01, c.ey02, c.ey03)
  let eyB : ZV4 := (c.eyB0, c.eyB1, c.eyB2, c.eyB3)
  m7_checkPos c && m7_checkAlg c && m7_checkA c &&
  m7_checkErrY c (0, 1) ey0 && m7_checkCorners c ((1, 1), (0, 1)) ey0 &&
  (!checkTB || (m7_checkErrY c m7_eps_eb_Z eyB && m7_checkCorners c m7_eb_Z eyB))

def m7_discC0 : M7CertZ where
  x0 := (-1, 1); x1 := (-1, 3); y0 := (-1, 1); y1 := (-1, 3)
  uc := ((-2, 3), (-2, 3)); r_q := (943, 2000); sgn := 1; permIdx := 0
  c00 := ((0, 1), (-1, 16)); c01 := ((-1, 1), (-1, 4)); c10 := ((15, 16), (-15, 64));
  c11 := ((0, 1), (1, 16))
  sg := ((679, 625), (59, 625)); st := ((5887, 10000), (-199, 1250))
  w0 := ((-9069, 10000), (849, 10000)); w1 := ((-5857, 5000), (-2051, 10000))
  dg := ((-781, 10000), (-3, 200)); dt := ((-13, 200), (1033, 5000))
  m_p0 := (33, 250); m_p1 := (123, 500)
  m_dp0 := (23, 200); m_dp1 := (73, 250)
  dw0 := (3, 100000); dw1 := (1, 20000)
  m_w0 := (911, 1000); m_w1 := (119, 100)
  ew0 := (121, 10000); ew1 := (79, 2500)
  sg_re := (987, 1000); st_re := (201, 500)
  sg_mag := (109, 100); st_mag := (609, 1000)
  res_g := (1, 20000); res_t := (3, 100000)
  ddg := (1, 20000); ddt := (1, 20000)
  eg := (19, 2000); et := (443, 10000)
  a00 := (0, 1); a01 := (49, 200); a02 := (969, 1000); a03 := (63, 1000)
  a10 := (49, 200); a11 := (0, 1); a12 := (63, 1000); a13 := (969, 1000)
  a20 := (969, 1000); a21 := (63, 1000); a22 := (0, 1); a23 := (49, 200)
  a30 := (63, 1000); a31 := (969, 1000); a32 := (49, 200); a33 := (0, 1)
  ey00 := (29, 1250); ey01 := (231, 10000); ey02 := (109, 1250); ey03 := (18, 625)
  eyB0 := (0, 1); eyB1 := (0, 1); eyB2 := (0, 1); eyB3 := (0, 1)

lemma m7_discC0_ok : m7_checkCertZ m7_discC0 false = true := by decide

def m7_discC1 : M7CertZ where
  x0 := (-1, 1); x1 := (-1, 3); y0 := (-1, 3); y1 := (1, 3)
  uc := ((-2, 3), (0, 1)); r_q := (943, 2000); sgn := 1; permIdx := 0
  c00 := ((0, 1), (-1, 16)); c01 := ((-1, 1), (-1, 4)); c10 := ((15, 16), (-15, 64));
  c11 := ((0, 1), (1, 16))
  sg := ((2181, 2000), (-109, 10000)); st := ((5623, 10000), (-7, 1250))
  w0 := ((-9107, 10000), (91, 5000)); w1 := ((-1189, 1000), (119, 5000))
  dg := ((-79, 1000), (9, 1000)); dt := ((-3, 500), (97, 400))
  m_p0 := (12, 125); m_p1 := (7, 40)
  m_dp0 := (23, 200); m_dp1 := (73, 250)
  dw0 := (1, 50000); dw1 := (3, 100000)
  m_w0 := (911, 1000); m_w1 := (119, 100)
  ew0 := (121, 10000); ew1 := (79, 2500)
  sg_re := (249, 250); st_re := (99, 250)
  sg_mag := (109, 100); st_mag := (281, 500)
  res_g := (1, 12500); res_t := (3, 50000)
  ddg := (1, 20000); ddt := (1, 50000)
  eg := (19, 2000); et := (31, 625)
  a00 := (0, 1); a01 := (49, 200); a02 := (969, 1000); a03 := (63, 1000)
  a10 := (49, 200); a11 := (0, 1); a12 := (63, 1000); a13 := (969, 1000)
  a20 := (969, 1000); a21 := (63, 1000); a22 := (0, 1); a23 := (49, 200)
  a30 := (63, 1000); a31 := (969, 1000); a32 := (49, 200); a33 := (0, 1)
  ey00 := (29, 1250); ey01 := (257, 10000); ey02 := (39, 400); ey03 := (59, 2000)
  eyB0 := (0, 1); eyB1 := (0, 1); eyB2 := (0, 1); eyB3 := (0, 1)

lemma m7_discC1_ok : m7_checkCertZ m7_discC1 false = true := by decide

def m7_discC2 : M7CertZ where
  x0 := (-1, 1); x1 := (-1, 3); y0 := (1, 3); y1 := (1, 1)
  uc := ((-2, 3), (2, 3)); r_q := (943, 2000); sgn := 1; permIdx := 0
  c00 := ((0, 1), (-1, 16)); c01 := ((-1, 1), (-1, 4)); c10 := ((15, 16), (-15, 64));
  c11 := ((0, 1), (1, 16))
  sg := ((10629, 10000), (-569, 5000)); st := ((29, 50), (289, 2000))
  w0 := ((-8739, 10000), (-467, 10000)); w1 := ((-11167, 10000), (2419, 10000))
  dg := ((-149, 2000), (161, 5000)); dt := ((63, 1250), (1969, 10000))
  m_p0 := (18, 125); m_p1 := (63, 250)
  m_dp0 := (143, 1000); m_dp1 := (38, 125)
  dw0 := (3, 50000); dw1 := (1, 25000)
  m_w0 := (219, 250); m_w1 := (1143, 1000)
  ew0 := (129, 10000); ew1 := (159, 5000)
  sg_re := (959, 1000); st_re := (381, 1000)
  sg_mag := (267, 250); st_mag := (597, 1000)
  res_g := (11, 100000); res_t := (1, 20000)
  ddg := (1, 20000); ddt := (3, 100000)
  eg := (49, 5000); et := (101, 2000)
  a00 := (0, 1); a01 := (49, 200); a02 := (969, 1000); a03 := (63, 1000)
  a10 := (49, 200); a11 := (0, 1); a12 := (63, 1000); a13 := (969, 1000)
  a20 := (969, 1000); a21 := (63, 1000); a22 := (0, 1); a23 := (49, 200)
  a30 := (63, 1000); a31 := (969, 1000); a32 := (49, 200); a33 := (0, 1)
  ey00 := (239, 10000); ey01 := (261, 10000); ey02 := (993, 10000); ey03 := (303, 10000)
  eyB0 := (0, 1); eyB1 := (0, 1); eyB2 := (0, 1); eyB3 := (0, 1)

lemma m7_discC2_ok : m7_checkCertZ m7_discC2 false = true := by decide

def m7_discC3 : M7CertZ where
  x0 := (-1, 3); x1 := (1, 3); y0 := (-1, 1); y1 := (-1, 3)
  uc := ((0, 1), (-2, 3)); r_q := (943, 2000); sgn := 1; permIdx := 0
  c00 := ((0, 1), (-1, 16)); c01 := ((-1, 1), (-1, 4)); c10 := ((15, 16), (-15, 64));
  c11 := ((0, 1), (1, 16))
  sg := ((9971, 10000), (383, 5000)); st := ((7189, 10000), (-659, 5000))
  w0 := ((-621, 625), (1131, 10000)); w1 := ((-9883, 10000), (-1527, 10000))
  dg := ((-71, 1250), (-119, 10000)); dt := ((-23, 1000), (471, 2500))
  m_p0 := (57, 500); m_p1 := (77, 500)
  m_dp0 := (173, 1000); m_dp1 := (29, 125)
  dw0 := (1, 50000); dw1 := (1, 20000)
  m_w0 := (1001, 1000); m_w1 := (1001, 1000)
  ew0 := (33, 2000); ew1 := (209, 10000)
  sg_re := (463, 500); st_re := (579, 1000)
  sg_mag := (1, 1); st_mag := (73, 100)
  res_g := (7, 100000); res_t := (3, 50000)
  ddg := (1, 20000); ddt := (9, 100000)
  eg := (33, 5000); et := (37, 1250)
  a00 := (0, 1); a01 := (49, 200); a02 := (969, 1000); a03 := (63, 1000)
  a10 := (49, 200); a11 := (0, 1); a12 := (63, 1000); a13 := (969, 1000)
  a20 := (969, 1000); a21 := (63, 1000); a22 := (0, 1); a23 := (49, 200)
  a30 := (63, 1000); a31 := (969, 1000); a32 := (49, 200); a33 := (0, 1)
  ey00 := (81, 5000); ey01 := (31, 2000); ey02 := (583, 10000); ey03 := (199, 10000)
  eyB0 := (0, 1); eyB1 := (0, 1); eyB2 := (0, 1); eyB3 := (0, 1)

lemma m7_discC3_ok : m7_checkCertZ m7_discC3 false = true := by decide

def m7_discC4 : M7CertZ where
  x0 := (-1, 3); x1 := (1, 3); y0 := (-1, 3); y1 := (1, 3)
  uc := ((0, 1), (0, 1)); r_q := (943, 2000); sgn := 1; permIdx := 0
  c00 := ((0, 1), (-1, 16)); c01 := ((-1, 1), (-1, 4)); c10 := ((15, 16), (-15, 64));
  c11 := ((0, 1), (1, 16))
  sg := ((1, 1), (0, 1)); st := ((7071, 10000), (0, 1))
  w0 := ((-1, 1), (0, 1)); w1 := ((-1, 1), (0, 1))
  dg := ((-23, 400), (3, 400)); dt := ((-53, 5000), (403, 2000))
  m_p0 := (0, 1); m_p1 := (0, 1)
  m_dp0 := (173, 1000); m_dp1 := (29, 125)
  dw0 := (0, 1); dw1 := (0, 1)
  m_w0 := (1, 1); m_w1 := (1, 1)
  ew0 := (41, 2500); ew1 := (13, 625)
  sg_re := (233, 250); st_re := (29, 50)
  sg_mag := (1, 1); st_mag := (707, 1000)
  res_g := (0, 1); res_t := (1, 100000)
  ddg := (0, 1); ddt := (1, 25000)
  eg := (13, 2000); et := (61, 2000)
  a00 := (0, 1); a01 := (49, 200); a02 := (969, 1000); a03 := (63, 1000)
  a10 := (49, 200); a11 := (0, 1); a12 := (63, 1000); a13 := (969, 1000)
  a20 := (969, 1000); a21 := (63, 1000); a22 := (0, 1); a23 := (49, 200)
  a30 := (63, 1000); a31 := (969, 1000); a32 := (49, 200); a33 := (0, 1)
  ey00 := (159, 10000); ey01 := (159, 10000); ey02 := (601, 10000); ey03 := (99, 5000)
  eyB0 := (0, 1); eyB1 := (0, 1); eyB2 := (0, 1); eyB3 := (0, 1)

lemma m7_discC4_ok : m7_checkCertZ m7_discC4 false = true := by decide

def m7_discC5 : M7CertZ where
  x0 := (-1, 3); x1 := (1, 3); y0 := (1, 3); y1 := (1, 1)
  uc := ((0, 1), (2, 3)); r_q := (943, 2000); sgn := 1; permIdx := 0
  c00 := ((0, 1), (-1, 16)); c01 := ((-1, 1), (-1, 4)); c10 := ((15, 16), (-15, 64));
  c11 := ((0, 1), (1, 16))
  sg := ((9773, 10000), (-751, 10000)); st := ((7047, 10000), (323, 2500))
  w0 := ((-4773, 5000), (-1087, 10000)); w1 := ((-1899, 2000), (1467, 10000))
  dg := ((-109, 2000), (263, 10000)); dt := ((7, 5000), (1807, 10000))
  m_p0 := (121, 1000); m_p1 := (159, 1000)
  m_dp0 := (193, 1000); m_dp1 := (247, 1000)
  dw0 := (3, 50000); dw1 := (1, 20000)
  m_w0 := (961, 1000); m_w1 := (961, 1000)
  ew0 := (43, 2500); ew1 := (213, 10000)
  sg_re := (903, 1000); st_re := (111, 200)
  sg_mag := (49, 50); st_mag := (179, 250)
  res_g := (1, 10000); res_t := (1, 12500)
  ddg := (1, 100000); ddt := (1, 10000)
  eg := (69, 10000); et := (163, 5000)
  a00 := (0, 1); a01 := (49, 200); a02 := (969, 1000); a03 := (63, 1000)
  a10 := (49, 200); a11 := (0, 1); a12 := (63, 1000); a13 := (969, 1000)
  a20 := (969, 1000); a21 := (63, 1000); a22 := (0, 1); a23 := (49, 200)
  a30 := (63, 1000); a31 := (969, 1000); a32 := (49, 200); a33 := (0, 1)
  ey00 := (169, 10000); ey01 := (17, 1000); ey02 := (321, 5000); ey03 := (21, 1000)
  eyB0 := (0, 1); eyB1 := (0, 1); eyB2 := (0, 1); eyB3 := (0, 1)

lemma m7_discC5_ok : m7_checkCertZ m7_discC5 false = true := by decide

def m7_discC6 : M7CertZ where
  x0 := (1, 3); x1 := (1, 1); y0 := (-1, 1); y1 := (-1, 3)
  uc := ((2, 3), (-2, 3)); r_q := (943, 2000); sgn := 1; permIdx := 0
  c00 := ((0, 1), (-1, 16)); c01 := ((-1, 1), (-1, 4)); c10 := ((15, 16), (-15, 64));
  c11 := ((0, 1), (1, 16))
  sg := ((4667, 5000), (623, 10000)); st := ((8451, 10000), (-1243, 10000))
  w0 := ((-453, 400), (1519, 10000)); w1 := ((-4337, 5000), (-1163, 10000))
  dg := ((-49, 1250), (-6, 625)); dt := ((-13, 10000), (969, 5000))
  m_p0 := (189, 1000); m_p1 := (189, 1000)
  m_dp0 := (29, 125); m_dp1 := (173, 1000)
  dw0 := (1, 100000); dw1 := (1, 20000)
  m_w0 := (1143, 1000); m_w1 := (219, 250)
  ew0 := (119, 5000); ew1 := (29, 2000)
  sg_re := (883, 1000); st_re := (89, 125)
  sg_mag := (187, 200); st_mag := (427, 500)
  res_g := (1, 20000); res_t := (1, 12500)
  ddg := (1, 20000); ddt := (1, 25000)
  eg := (47, 10000); et := (273, 10000)
  a00 := (0, 1); a01 := (49, 200); a02 := (969, 1000); a03 := (63, 1000)
  a10 := (49, 200); a11 := (0, 1); a12 := (63, 1000); a13 := (969, 1000)
  a20 := (969, 1000); a21 := (63, 1000); a22 := (0, 1); a23 := (49, 200)
  a30 := (63, 1000); a31 := (969, 1000); a32 := (49, 200); a33 := (0, 1)
  ey00 := (29, 2500); ey01 := (141, 10000); ey02 := (67, 1250); ey03 := (3, 200)
  eyB0 := (0, 1); eyB1 := (0, 1); eyB2 := (0, 1); eyB3 := (0, 1)

lemma m7_discC6_ok : m7_checkCertZ m7_discC6 false = true := by decide

def m7_discC7 : M7CertZ where
  x0 := (1, 3); x1 := (1, 1); y0 := (-1, 3); y1 := (1, 3)
  uc := ((2, 3), (0, 1)); r_q := (943, 2000); sgn := 1; permIdx := 0
  c00 := ((0, 1), (-1, 16)); c01 := ((-1, 1), (-1, 4)); c10 := ((15, 16), (-15, 64));
  c11 := ((0, 1), (1, 16))
  sg := ((1871, 2000), (47, 5000)); st := ((2099, 2500), (21, 2500))
  w0 := ((-714, 625), (-229, 10000)); w1 := ((-7, 8), (-7, 400))
  dg := ((-199, 5000), (33, 5000)); dt := ((-73, 5000), (2007, 10000))
  m_p0 := (27, 200); m_p1 := (27, 200)
  m_dp0 := (29, 125); m_dp1 := (173, 1000)
  dw0 := (1, 20000); dw1 := (1, 100000)
  m_w0 := (1143, 1000); m_w1 := (219, 250)
  ew0 := (239, 10000); ew1 := (9, 625)
  sg_re := (111, 125); st_re := (179, 250)
  sg_mag := (187, 200); st_mag := (839, 1000)
  res_g := (3, 25000); res_t := (7, 100000)
  ddg := (1, 25000); ddt := (7, 100000)
  eg := (23, 5000); et := (139, 5000)
  a00 := (0, 1); a01 := (49, 200); a02 := (969, 1000); a03 := (63, 1000)
  a10 := (49, 200); a11 := (0, 1); a12 := (63, 1000); a13 := (969, 1000)
  a20 := (969, 1000); a21 := (63, 1000); a22 := (0, 1); a23 := (49, 200)
  a30 := (63, 1000); a31 := (969, 1000); a32 := (49, 200); a33 := (0, 1)
  ey00 := (113, 10000); ey01 := (9, 625); ey02 := (273, 5000); ey03 := (37, 2500)
  eyB0 := (0, 1); eyB1 := (0, 1); eyB2 := (0, 1); eyB3 := (0, 1)

lemma m7_discC7_ok : m7_checkCertZ m7_discC7 false = true := by decide

def m7_discC8 : M7CertZ where
  x0 := (1, 3); x1 := (1, 1); y0 := (1, 3); y1 := (1, 1)
  uc := ((2, 3), (2, 3)); r_q := (943, 2000); sgn := 1; permIdx := 0
  c00 := ((0, 1), (-1, 16)); c01 := ((-1, 1), (-1, 4)); c10 := ((15, 16), (-15, 64));
  c11 := ((0, 1), (1, 16))
  sg := ((229, 250), (-107, 2500)); st := ((4129, 5000), (173, 1250))
  w0 := ((-5407, 5000), (-1893, 10000)); w1 := ((-2093, 2500), (49, 625))
  dg := ((-19, 500), (14, 625)); dt := ((-273, 10000), (929, 5000))
  m_p0 := (197, 1000); m_p1 := (197, 1000)
  m_dp0 := (247, 1000); m_dp1 := (193, 1000)
  dw0 := (1, 20000); dw1 := (1, 25000)
  m_w0 := (549, 500); m_w1 := (841, 1000)
  ew0 := (61, 2500); ew1 := (3, 200)
  sg_re := (863, 1000); st_re := (681, 1000)
  sg_mag := (229, 250); st_mag := (837, 1000)
  res_g := (3, 100000); res_t := (9, 100000)
  ddg := (1, 20000); ddt := (1, 50000)
  eg := (1, 200); et := (37, 1250)
  a00 := (0, 1); a01 := (49, 200); a02 := (969, 1000); a03 := (63, 1000)
  a10 := (49, 200); a11 := (0, 1); a12 := (63, 1000); a13 := (969, 1000)
  a20 := (969, 1000); a21 := (63, 1000); a22 := (0, 1); a23 := (49, 200)
  a30 := (63, 1000); a31 := (969, 1000); a32 := (49, 200); a33 := (0, 1)
  ey00 := (123, 10000); ey01 := (153, 10000); ey02 := (581, 10000); ey03 := (2, 125)
  eyB0 := (0, 1); eyB1 := (0, 1); eyB2 := (0, 1); eyB3 := (0, 1)

lemma m7_discC8_ok : m7_checkCertZ m7_discC8 false = true := by decide

def m7_sphC0 : M7CertZ where
  x0 := (-71, 100); x1 := (-59, 100); y0 := (3521, 5000); y1 := (323, 400)
  uc := ((-21, 32), (3, 4)); r_q := (439, 5000); sgn := -1; permIdx := 2
  c00 := ((0, 1), (0, 1)); c01 := ((-47, 48), (11, 48)); c10 := ((1128, 1165), (264, 1165));
  c11 := ((0, 1), (0, 1))
  sg := ((10557, 10000), (-627, 5000)); st := ((5863, 10000), (4, 25))
  w0 := ((-2169, 2500), (-69, 1250)); w1 := ((-10989, 10000), (331, 1250))
  dg := ((-183, 2500), (87, 2500)); dt := ((261, 5000), (1877, 10000))
  m_p0 := (77, 500); m_p1 := (267, 1000)
  m_dp0 := (37, 250); m_dp1 := (153, 500)
  dw0 := (3, 100000); dw1 := (3, 50000)
  m_w0 := (87, 100); m_w1 := (1131, 1000)
  ew0 := (3, 5000); ew1 := (3, 2500)
  sg_re := (1033, 1000); st_re := (269, 500)
  sg_mag := (1063, 1000); st_mag := (607, 1000)
  res_g := (13, 100000); res_t := (1, 50000)
  ddg := (1, 20000); ddt := (3, 100000)
  eg := (1, 2000); et := (17, 10000)
  a00 := (0, 1); a01 := (57, 250); a02 := (487, 500); a03 := (0, 1)
  a10 := (57, 250); a11 := (0, 1); a12 := (0, 1); a13 := (487, 500)
  a20 := (487, 500); a21 := (0, 1); a22 := (0, 1); a23 := (57, 250)
  a30 := (0, 1); a31 := (487, 500); a32 := (57, 250); a33 := (0, 1)
  ey00 := (7, 5000); ey01 := (9, 10000); ey02 := (7, 2000); ey03 := (7, 5000)
  eyB0 := (7, 5000); eyB1 := (9, 10000); eyB2 := (7, 2000); eyB3 := (3, 2000)

lemma m7_sphC0_ok : m7_checkCertZ m7_sphC0 true = true := by decide

def m7_sphC1 : M7CertZ where
  x0 := (-59, 100); x1 := (-23, 50); y0 := (4037, 5000); y1 := (111, 125)
  uc := ((-17, 32), (27, 32)); r_q := (839, 10000); sgn := 1; permIdx := 10
  c00 := ((23, 24), (0, 1)); c01 := ((-5, 24), (5, 24)); c10 := ((11, 48), (11, 48));
  c11 := ((521, 552), (0, 1))
  sg := ((5157, 5000), (-649, 5000)); st := ((3067, 5000), (1711, 10000))
  w0 := ((-544, 625), (-761, 10000)); w1 := ((-10469, 10000), (2677, 10000))
  dg := ((-341, 5000), (363, 10000)); dt := ((417, 10000), (351, 2000))
  m_p0 := (161, 1000); m_p1 := (263, 1000)
  m_dp0 := (81, 500); m_dp1 := (149, 500)
  dw0 := (3, 50000); dw1 := (3, 100000)
  m_w0 := (437, 500); m_w1 := (1081, 1000)
  ew0 := (3, 5000); ew1 := (11, 10000)
  sg_re := (1009, 1000); st_re := (283, 500)
  sg_mag := (1039, 1000); st_mag := (159, 250)
  res_g := (7, 100000); res_t := (3, 50000)
  ddg := (3, 100000); ddt := (3, 50000)
  eg := (1, 2000); et := (3, 2000)
  a00 := (119, 125); a01 := (219, 1000); a02 := (219, 1000); a03 := (1, 125)
  a10 := (219, 1000); a11 := (119, 125); a12 := (1, 125); a13 := (219, 1000)
  a20 := (219, 1000); a21 := (1, 125); a22 := (119, 125); a23 := (219, 1000)
  a30 := (1, 125); a31 := (219, 1000); a32 := (219, 1000); a33 := (119, 125)
  ey00 := (17, 5000); ey01 := (9, 5000); ey02 := (9, 5000); ey03 := (3, 5000)
  eyB0 := (9, 2500); eyB1 := (19, 10000); eyB2 := (19, 10000); eyB3 := (7, 10000)

lemma m7_sphC1_ok : m7_checkCertZ m7_sphC1 true = true := by decide

def m7_sphC2 : M7CertZ where
  x0 := (-23, 50); x1 := (-1, 5); y0 := (8879, 10000); y1 := (4899, 5000)
  uc := ((-11, 32), (15, 16)); r_q := (1521, 10000); sgn := -1; permIdx := 10
  c00 := ((-15, 16), (-1, 48)); c01 := ((-11, 48), (11, 48)); c10 := ((11, 48), (11, 48));
  c11 := ((-15465, 16208), (1031, 48624))
  sg := ((5001, 5000), (-641, 5000)); st := ((1297, 2000), (1807, 10000))
  w0 := ((-4399, 5000), (-1061, 10000)); w1 := ((-123, 125), (641, 2500))
  dg := ((-77, 1250), (37, 1000)); dt := ((263, 10000), (1653, 10000))
  m_p0 := (171, 1000); m_p1 := (32, 125)
  m_dp0 := (181, 1000); m_dp1 := (57, 200)
  dw0 := (3, 50000); dw1 := (1, 25000)
  m_w0 := (887, 1000); m_w1 := (1017, 1000)
  ew0 := (17, 10000); ew1 := (7, 2500)
  sg_re := (121, 125); st_re := (581, 1000)
  sg_mag := (126, 125); st_mag := (673, 1000)
  res_g := (7, 100000); res_t := (13, 100000)
  ddg := (1, 20000); ddt := (1, 20000)
  eg := (1, 1000); et := (19, 5000)
  a00 := (473, 500); a01 := (23, 100); a02 := (23, 100); a03 := (23, 1000)
  a10 := (23, 100); a11 := (473, 500); a12 := (23, 1000); a13 := (23, 100)
  a20 := (23, 100); a21 := (23, 1000); a22 := (473, 500); a23 := (23, 100)
  a30 := (23, 1000); a31 := (23, 100); a32 := (23, 100); a33 := (473, 500)
  ey00 := (83, 10000); ey01 := (19, 5000); ey02 := (19, 5000); ey03 := (3, 2500)
  eyB0 := (21, 2500); eyB1 := (1, 250); eyB2 := (1, 250); eyB3 := (13, 10000)

lemma m7_sphC2_ok : m7_checkCertZ m7_sphC2 true = true := by decide

def m7_sphC3 : M7CertZ where
  x0 := (-1, 5); x1 := (1, 10); y0 := (9797, 10000); y1 := (1, 1)
  uc := ((-1, 16), (1, 1)); r_q := (819, 5000); sgn := 1; permIdx := 5
  c00 := ((-15, 16), (1, 48)); c01 := ((-1, 4), (13, 48)); c10 := ((1, 4), (11, 48));
  c11 := ((-30247, 32416), (-3097, 97248))
  sg := ((4817, 5000), (-1149, 10000)); st := ((869, 1250), (373, 2000))
  w0 := ((-453, 500), (-297, 2000)); w1 := ((-9149, 10000), (443, 2000))
  dg := ((-533, 10000), (357, 10000)); dt := ((7, 1250), (1607, 10000))
  m_p0 := (23, 125); m_p1 := (123, 500)
  m_dp0 := (51, 250); m_dp1 := (53, 200)
  dw0 := (1, 25000); dw1 := (1, 25000)
  m_w0 := (919, 1000); m_w1 := (471, 500)
  ew0 := (21, 10000); ew1 := (27, 10000)
  sg_re := (933, 1000); st_re := (627, 1000)
  sg_mag := (97, 100); st_mag := (719, 1000)
  res_g := (3, 25000); res_t := (7, 100000)
  ddg := (3, 100000); ddt := (1, 12500)
  eg := (1, 1000); et := (19, 5000)
  a00 := (117, 125); a01 := (1, 4); a02 := (251, 1000); a03 := (27, 1000)
  a10 := (1, 4); a11 := (117, 125); a12 := (27, 1000); a13 := (251, 1000)
  a20 := (251, 1000); a21 := (27, 1000); a22 := (117, 125); a23 := (1, 4)
  a30 := (27, 1000); a31 := (251, 1000); a32 := (1, 4); a33 := (117, 125)
  ey00 := (83, 10000); ey01 := (1, 250); ey02 := (1, 250); ey03 := (7, 5000)
  eyB0 := (21, 2500); eyB1 := (41, 10000); eyB2 := (41, 10000); eyB3 := (7, 5000)

lemma m7_sphC3_ok : m7_checkCertZ m7_sphC3 true = true := by decide

def m7_sphC4 : M7CertZ where
  x0 := (1, 10); x1 := (2, 5); y0 := (1833, 2000); y1 := (199, 200)
  uc := ((1, 4), (31, 32)); r_q := (1589, 10000); sgn := 1; permIdx := 4
  c00 := ((-15, 16), (0, 1)); c01 := ((-13, 48), (-13, 48)); c10 := ((1, 4), (-13, 48));
  c11 := ((-1979, 2160), (-13, 2160))
  sg := ((4673, 5000), (-907, 10000)); st := ((3731, 5000), (1827, 10000))
  w0 := ((-9561, 10000), (-939, 5000)); w1 := ((-2163, 2500), (106, 625))
  dg := ((-229, 5000), (321, 10000)); dt := ((-131, 10000), (1653, 10000))
  m_p0 := (49, 250); m_p1 := (231, 1000)
  m_dp0 := (113, 500); m_dp1 := (239, 1000)
  dw0 := (1, 25000); dw1 := (3, 50000)
  m_w0 := (39, 40); m_w1 := (441, 500)
  ew0 := (23, 10000); ew1 := (11, 5000)
  sg_re := (91, 100); st_re := (171, 250)
  sg_mag := (469, 500); st_mag := (96, 125)
  res_g := (9, 100000); res_t := (9, 100000)
  ddg := (3, 100000); ddt := (7, 100000)
  eg := (9, 10000); et := (17, 5000)
  a00 := (927, 1000); a01 := (34, 125); a02 := (261, 1000); a03 := (3, 250)
  a10 := (34, 125); a11 := (927, 1000); a12 := (3, 250); a13 := (261, 1000)
  a20 := (261, 1000); a21 := (3, 250); a22 := (927, 1000); a23 := (34, 125)
  a30 := (3, 250); a31 := (261, 1000); a32 := (34, 125); a33 := (927, 1000)
  ey00 := (37, 5000); ey01 := (37, 10000); ey02 := (9, 2500); ey03 := (3, 2500)
  eyB0 := (19, 2500); eyB1 := (19, 5000); eyB2 := (37, 10000); eyB3 := (3, 2500)

lemma m7_sphC4_ok : m7_checkCertZ m7_sphC4 true = true := by decide

def m7_sphC5 : M7CertZ where
  x0 := (2, 5); x1 := (17, 25); y0 := (1833, 2500); y1 := (4583, 5000)
  uc := ((17, 32), (13, 16)); r_q := (227, 1250); sgn := -1; permIdx := 4
  c00 := ((11, 12), (1, 48)); c01 := ((-7, 24), (-7, 24)); c10 := ((7, 24), (-7, 24));
  c11 := ((5258, 5811), (-239, 11622))
  sg := ((1839, 2000), (-38, 625)); st := ((3987, 5000), (1613, 10000))
  w0 := ((-10307, 10000), (-2013, 10000)); w1 := ((-8417, 10000), (559, 5000))
  dg := ((-403, 10000), (53, 2000)); dt := ((-247, 10000), (443, 2500))
  m_p0 := (1, 5); m_p1 := (211, 1000)
  m_dp0 := (241, 1000); m_dp1 := (21, 100)
  dw0 := (1, 20000); dw1 := (1, 25000)
  m_w0 := (1051, 1000); m_w1 := (17, 20)
  ew0 := (17, 5000); ew1 := (1, 400)
  sg_re := (449, 500); st_re := (92, 125)
  sg_mag := (921, 1000); st_mag := (813, 1000)
  res_g := (9, 100000); res_t := (1, 20000)
  ddg := (3, 100000); ddt := (1, 50000)
  eg := (1, 1000); et := (21, 5000)
  a00 := (911, 1000); a01 := (73, 250); a02 := (73, 250); a03 := (11, 500)
  a10 := (73, 250); a11 := (911, 1000); a12 := (11, 500); a13 := (73, 250)
  a20 := (73, 250); a21 := (11, 500); a22 := (911, 1000); a23 := (73, 250)
  a30 := (11, 500); a31 := (73, 250); a32 := (73, 250); a33 := (911, 1000)
  ey00 := (9, 1000); ey01 := (9, 2000); ey02 := (9, 2000); ey03 := (3, 2000)
  eyB0 := (91, 10000); eyB1 := (23, 5000); eyB2 := (23, 5000); eyB3 := (1, 625)

lemma m7_sphC5_ok : m7_checkCertZ m7_sphC5 true = true := by decide

def m7_sphC6 : M7CertZ where
  x0 := (17, 25); x1 := (71, 100); y0 := (3521, 5000); y1 := (7333, 10000)
  uc := ((11, 16), (23, 32)); r_q := (67, 2500); sgn := 1; permIdx := 11
  c00 := ((-43, 48), (0, 1)); c01 := ((5, 16), (-5, 16)); c10 := ((-7, 24), (-5, 16));
  c11 := ((-623, 688), (5, 688))
  sg := ((114, 125), (-457, 10000)); st := ((4141, 5000), (743, 5000))
  w0 := ((-5393, 5000), (-511, 2500)); w1 := ((-8297, 10000), (417, 5000))
  dg := ((-373, 10000), (47, 2000)); dt := ((-293, 10000), (1843, 10000))
  m_p0 := (21, 100); m_p1 := (26, 125)
  m_dp0 := (251, 1000); m_dp1 := (193, 1000)
  dw0 := (1, 25000); dw1 := (3, 100000)
  m_w0 := (549, 500); m_w1 := (417, 500)
  ew0 := (3, 10000); ew1 := (1, 5000)
  sg_re := (227, 250); st_re := (101, 125)
  sg_mag := (913, 1000); st_mag := (841, 1000)
  res_g := (7, 100000); res_t := (1, 10000)
  ddg := (1, 20000); ddt := (1, 12500)
  eg := (1, 5000); et := (1, 2000)
  a00 := (901, 1000); a01 := (313, 1000); a02 := (303, 1000); a03 := (7, 1000)
  a10 := (313, 1000); a11 := (901, 1000); a12 := (7, 1000); a13 := (303, 1000)
  a20 := (303, 1000); a21 := (7, 1000); a22 := (901, 1000); a23 := (313, 1000)
  a30 := (7, 1000); a31 := (303, 1000); a32 := (313, 1000); a33 := (901, 1000)
  ey00 := (13, 10000); ey01 := (1, 1250); ey02 := (1, 1250); ey03 := (1, 2500)
  eyB0 := (7, 5000); eyB1 := (9, 10000); eyB2 := (9, 10000); eyB3 := (1, 2000)

lemma m7_sphC6_ok : m7_checkCertZ m7_sphC6 true = true := by decide

def m7_sphC7 : M7CertZ where
  x0 := (3521, 5000); x1 := (8661, 10000); y0 := (-71, 100); y1 := (-1, 2)
  uc := ((25, 32), (-19, 32)); r_q := (18, 125); sgn := -1; permIdx := 4
  c00 := ((13, 16), (-1, 48)); c01 := ((-5, 12), (-19, 48)); c10 := ((5, 12), (-5, 12));
  c11 := ((7427, 9132), (24, 761))
  sg := ((463, 500), (137, 2500)); st := ((347, 400), (-1099, 10000))
  w0 := ((-5839, 5000), (1399, 10000)); w1 := ((-1709, 2000), (-203, 2000))
  dg := ((-183, 5000), (-19, 2500)); dt := ((-1, 2500), (124, 625))
  m_p0 := (101, 500); m_p1 := (24, 125)
  m_dp0 := (121, 500); m_dp1 := (81, 500)
  dw0 := (3, 100000); dw1 := (1, 20000)
  m_w0 := (1177, 1000); m_w1 := (861, 1000)
  ew0 := (3, 1250); ew1 := (7, 5000)
  sg_re := (114, 125); st_re := (207, 250)
  sg_mag := (927, 1000); st_mag := (437, 500)
  res_g := (3, 100000); res_t := (1, 12500)
  ddg := (1, 20000); ddt := (1, 10000)
  eg := (3, 5000); et := (13, 5000)
  a00 := (813, 1000); a01 := (407, 1000); a02 := (417, 1000); a03 := (27, 1000)
  a10 := (407, 1000); a11 := (813, 1000); a12 := (27, 1000); a13 := (417, 1000)
  a20 := (417, 1000); a21 := (27, 1000); a22 := (813, 1000); a23 := (407, 1000)
  a30 := (27, 1000); a31 := (417, 1000); a32 := (407, 1000); a33 := (813, 1000)
  ey00 := (27, 5000); ey01 := (33, 10000); ey02 := (33, 10000); ey03 := (13, 10000)
  eyB0 := (11, 2000); eyB1 := (17, 5000); eyB2 := (7, 2000); eyB3 := (7, 5000)

lemma m7_sphC7_ok : m7_checkCertZ m7_sphC7 true = true := by decide

def m7_sphC8 : M7CertZ where
  x0 := (433, 500); x1 := (4889, 5000); y0 := (-1, 2); y1 := (-21, 100)
  uc := ((15, 16), (-11, 32)); r_q := (1719, 10000); sgn := 1; permIdx := 7
  c00 := ((13, 16), (0, 1)); c01 := ((-19, 48), (-19, 48)); c10 := ((5, 12), (-19, 48));
  c11 := ((521, 624), (-19, 1872))
  sg := ((9173, 10000), (359, 10000)); st := ((4493, 5000), (-147, 2500))
  w0 := ((-153, 125), (727, 10000)); w1 := ((-4201, 5000), (-329, 5000))
  dg := ((-167, 5000), (-3, 2000)); dt := ((-11, 2000), (2069, 10000))
  m_p0 := (213, 1000); m_p1 := (189, 1000)
  m_dp0 := (51, 200); m_dp1 := (73, 500)
  dw0 := (1, 20000); dw1 := (3, 100000)
  m_w0 := (1227, 1000); m_w1 := (843, 1000)
  ew0 := (37, 10000); ew1 := (17, 10000)
  sg_re := (113, 125); st_re := (857, 1000)
  sg_mag := (459, 500); st_mag := (9, 10)
  res_g := (1, 12500); res_t := (3, 20000)
  ddg := (3, 100000); ddt := (3, 50000)
  eg := (7, 10000); et := (9, 2500)
  a00 := (103, 125); a01 := (99, 250); a02 := (407, 1000); a03 := (13, 1000)
  a10 := (99, 250); a11 := (103, 125); a12 := (13, 1000); a13 := (407, 1000)
  a20 := (407, 1000); a21 := (13, 1000); a22 := (103, 125); a23 := (99, 250)
  a30 := (13, 1000); a31 := (407, 1000); a32 := (99, 250); a33 := (103, 125)
  ey00 := (9, 1250); ey01 := (21, 5000); ey02 := (43, 10000); ey03 := (7, 5000)
  eyB0 := (37, 5000); eyB1 := (43, 10000); eyB2 := (11, 2500); eyB3 := (7, 5000)

lemma m7_sphC8_ok : m7_checkCertZ m7_sphC8 true = true := by decide

def m7_sphC9 : M7CertZ where
  x0 := (9777, 10000); x1 := (1, 1); y0 := (-21, 100); y1 := (9, 100)
  uc := ((1, 1), (-1, 16)); r_q := (771, 5000); sgn := 1; permIdx := 7
  c00 := ((5, 6), (-1, 24)); c01 := ((-3, 8), (-3, 8)); c10 := ((19, 48), (-3, 8));
  c11 := ((5463, 6416), (213, 6416))
  sg := ((9123, 10000), (177, 10000)); st := ((568, 625), (1, 2000))
  w0 := ((-6209, 5000), (-171, 10000)); w1 := ((-8319, 10000), (-323, 10000))
  dg := ((-4, 125), (49, 10000)); dt := ((-73, 5000), (2097, 10000))
  m_p0 := (109, 500); m_p1 := (47, 250)
  m_dp0 := (131, 500); m_dp1 := (143, 1000)
  dw0 := (3, 50000); dw1 := (3, 50000)
  m_w0 := (621, 500); m_w1 := (833, 1000)
  ew0 := (31, 10000); ew1 := (7, 5000)
  sg_re := (901, 1000); st_re := (873, 1000)
  sg_mag := (114, 125); st_mag := (227, 250)
  res_g := (1, 12500); res_t := (1, 12500)
  ddg := (1, 20000); ddt := (11, 100000)
  eg := (3, 5000); et := (3, 1000)
  a00 := (843, 1000); a01 := (47, 125); a02 := (193, 500); a03 := (39, 1000)
  a10 := (47, 125); a11 := (843, 1000); a12 := (39, 1000); a13 := (193, 500)
  a20 := (193, 500); a21 := (39, 1000); a22 := (843, 1000); a23 := (47, 125)
  a30 := (39, 1000); a31 := (193, 500); a32 := (47, 125); a33 := (843, 1000)
  ey00 := (61, 10000); ey01 := (7, 2000); ey02 := (7, 2000); ey03 := (13, 10000)
  eyB0 := (63, 10000); eyB1 := (9, 2500); eyB2 := (9, 2500); eyB3 := (7, 5000)

lemma m7_sphC9_ok : m7_checkCertZ m7_sphC9 true = true := by decide

def m7_sphC10 : M7CertZ where
  x0 := (1151, 1250); x1 := (249, 250); y0 := (9, 100); y1 := (39, 100)
  uc := ((31, 32), (1, 4)); r_q := (1671, 10000); sgn := 1; permIdx := 7
  c00 := ((41, 48), (1, 48)); c01 := ((-17, 48), (-17, 48)); c10 := ((17, 48), (-17, 48));
  c11 := ((35383, 40368), (-863, 40368))
  sg := ((909, 1000), (-3, 1000)); st := ((8961, 10000), (81, 1250))
  w0 := ((-303, 250), (-227, 2000)); w1 := ((-4131, 5000), (11, 2000))
  dg := ((-81, 2500), (3, 250)); dt := ((-123, 5000), (513, 2500))
  m_p0 := (109, 500); m_p1 := (24, 125)
  m_dp0 := (263, 1000); m_dp1 := (153, 1000)
  dw0 := (1, 20000); dw1 := (1, 50000)
  m_w0 := (609, 500); m_w1 := (827, 1000)
  ew0 := (9, 2500); ew1 := (17, 10000)
  sg_re := (112, 125); st_re := (427, 500)
  sg_mag := (909, 1000); st_mag := (449, 500)
  res_g := (9, 100000); res_t := (1, 6250)
  ddg := (1, 25000); ddt := (7, 100000)
  eg := (7, 10000); et := (9, 2500)
  a00 := (433, 500); a01 := (71, 200); a02 := (71, 200); a03 := (3, 125)
  a10 := (71, 200); a11 := (433, 500); a12 := (3, 125); a13 := (71, 200)
  a20 := (71, 200); a21 := (3, 125); a22 := (433, 500); a23 := (71, 200)
  a30 := (3, 125); a31 := (71, 200); a32 := (71, 200); a33 := (433, 500)
  ey00 := (37, 5000); ey01 := (1, 250); ey02 := (1, 250); ey03 := (13, 10000)
  eyB0 := (3, 400); eyB1 := (41, 10000); eyB2 := (41, 10000); eyB3 := (7, 5000)

lemma m7_sphC10_ok : m7_checkCertZ m7_sphC10 true = true := by decide

def m7_sphC11 : M7CertZ where
  x0 := (7423, 10000); x1 := (9209, 10000); y0 := (39, 100); y1 := (67, 100)
  uc := ((27, 32), (17, 32)); r_q := (87, 500); sgn := 1; permIdx := 11
  c00 := ((-43, 48), (0, 1)); c01 := ((5, 16), (-1, 3)); c10 := ((-17, 48), (-1, 3));
  c11 := ((-1793, 2064), (-2, 129))
  sg := ((9087, 10000), (-257, 10000)); st := ((4317, 5000), (1177, 10000))
  w0 := ((-11441, 10000), (-1799, 10000)); w1 := ((-8251, 10000), (467, 10000))
  dg := ((-69, 2000), (187, 10000)); dt := ((-3, 100), (1947, 10000))
  m_p0 := (43, 200); m_p1 := (199, 1000)
  m_dp0 := (129, 500); m_dp1 := (173, 1000)
  dw0 := (1, 50000); dw1 := (1, 50000)
  m_w0 := (1159, 1000); m_w1 := (827, 1000)
  ew0 := (9, 2500); ew1 := (19, 10000)
  sg_re := (893, 1000); st_re := (813, 1000)
  sg_mag := (909, 1000); st_mag := (871, 1000)
  res_g := (3, 100000); res_t := (3, 50000)
  ddg := (3, 100000); ddt := (1, 12500)
  eg := (7, 10000); et := (19, 5000)
  a00 := (883, 1000); a01 := (167, 500); a02 := (167, 500); a03 := (2, 125)
  a10 := (167, 500); a11 := (883, 1000); a12 := (2, 125); a13 := (167, 500)
  a20 := (167, 500); a21 := (2, 125); a22 := (883, 1000); a23 := (167, 500)
  a30 := (2, 125); a31 := (167, 500); a32 := (167, 500); a33 := (883, 1000)
  ey00 := (39, 5000); ey01 := (39, 10000); ey02 := (39, 10000); ey03 := (3, 2500)
  eyB0 := (79, 10000); eyB1 := (41, 10000); eyB2 := (41, 10000); eyB3 := (13, 10000)

lemma m7_sphC11_ok : m7_checkCertZ m7_sphC11 true = true := by decide

def m7_sphC12 : M7CertZ where
  x0 := (3521, 5000); x1 := (464, 625); y0 := (67, 100); y1 := (71, 100)
  uc := ((23, 32), (11, 16)); r_q := (327, 10000); sgn := 1; permIdx := 11
  c00 := ((-43, 48), (0, 1)); c01 := ((5, 16), (-5, 16)); c10 := ((-5, 16), (-5, 16));
  c11 := ((-309, 344), (0, 1))
  sg := ((1139, 1250), (-21, 500)); st := ((8349, 10000), (1437, 10000))
  w0 := ((-5453, 5000), (-2017, 10000)); w1 := ((-2071, 2500), (153, 2000))
  dg := ((-367, 10000), (227, 10000)); dt := ((-297, 10000), (931, 5000))
  m_p0 := (211, 1000); m_p1 := (103, 500)
  m_dp0 := (253, 1000); m_dp1 := (19, 100)
  dw0 := (1, 25000); dw1 := (1, 20000)
  m_w0 := (111, 100); m_w1 := (104, 125)
  ew0 := (3, 10000); ew1 := (3, 10000)
  sg_re := (907, 1000); st_re := (407, 500)
  sg_mag := (114, 125); st_mag := (847, 1000)
  res_g := (13, 100000); res_t := (1, 100000)
  ddg := (1, 25000); ddt := (3, 50000)
  eg := (3, 10000); et := (1, 2000)
  a00 := (449, 500); a01 := (313, 1000); a02 := (313, 1000); a03 := (1, 500)
  a10 := (313, 1000); a11 := (449, 500); a12 := (1, 500); a13 := (313, 1000)
  a20 := (313, 1000); a21 := (1, 500); a22 := (449, 500); a23 := (313, 1000)
  a30 := (1, 500); a31 := (313, 1000); a32 := (313, 1000); a33 := (449, 500)
  ey00 := (7, 5000); ey01 := (1, 1000); ey02 := (1, 1000); ey03 := (1, 2000)
  eyB0 := (1, 625); eyB1 := (11, 10000); eyB2 := (11, 10000); eyB3 := (3, 5000)

lemma m7_sphC12_ok : m7_checkCertZ m7_sphC12 true = true := by decide

def m7_sphC13 : M7CertZ where
  x0 := (-71, 100); x1 := (-59, 100); y0 := (-323, 400); y1 := (-3521, 5000)
  uc := ((-21, 32), (-3, 4)); r_q := (439, 5000); sgn := 1; permIdx := 6
  c00 := ((9, 16), (0, 1)); c01 := ((-7, 12), (-7, 12)); c10 := ((75, 128), (-75, 128));
  c11 := ((9, 16), (0, 1))
  sg := ((10821, 10000), (107, 1000)); st := ((5963, 10000), (-877, 5000))
  w0 := ((-4523, 5000), (467, 5000)); w1 := ((-2319, 2000), (-579, 2500))
  dg := ((-193, 2500), (-179, 10000)); dt := ((-27, 400), (991, 5000))
  m_p0 := (141, 1000); m_p1 := (259, 1000)
  m_dp0 := (59, 500); m_dp1 := (73, 250)
  dw0 := (1, 25000); dw1 := (3, 50000)
  m_w0 := (91, 100); m_w1 := (1183, 1000)
  ew0 := (3, 5000); ew1 := (3, 2500)
  sg_re := (531, 500); st_re := (273, 500)
  sg_mag := (1087, 1000); st_mag := (621, 1000)
  res_g := (1, 25000); res_t := (1, 20000)
  ddg := (3, 100000); ddt := (3, 50000)
  eg := (1, 2000); et := (1, 625)
  a00 := (563, 1000); a01 := (117, 200); a02 := (117, 200); a03 := (0, 1)
  a10 := (117, 200); a11 := (563, 1000); a12 := (0, 1); a13 := (117, 200)
  a20 := (117, 200); a21 := (0, 1); a22 := (563, 1000); a23 := (117, 200)
  a30 := (0, 1); a31 := (117, 200); a32 := (117, 200); a33 := (563, 1000)
  ey00 := (31, 10000); ey01 := (13, 5000); ey02 := (13, 5000); ey03 := (13, 10000)
  eyB0 := (2, 625); eyB1 := (27, 10000); eyB2 := (27, 10000); eyB3 := (7, 5000)

lemma m7_sphC13_ok : m7_checkCertZ m7_sphC13 true = true := by decide

def m7_sphC14 : M7CertZ where
  x0 := (-59, 100); x1 := (-47, 100); y0 := (-8827, 10000); y1 := (-4037, 5000)
  uc := ((-17, 32), (-27, 32)); r_q := (363, 5000); sgn := 1; permIdx := 3
  c00 := ((-13, 24), (0, 1)); c01 := ((-29, 48), (7, 12)); c10 := ((11803, 19500), (2849, 4875));
  c11 := ((-13, 24), (0, 1))
  sg := ((5299, 5000), (581, 5000)); st := ((3131, 5000), (-371, 2000))
  w0 := ((-4563, 5000), (1091, 10000)); w1 := ((-11097, 10000), (-154, 625))
  dg := ((-723, 10000), (-101, 5000)); dt := ((-587, 10000), (931, 5000))
  m_p0 := (73, 500); m_p1 := (127, 500)
  m_dp0 := (131, 1000); m_dp1 := (141, 500)
  dw0 := (3, 50000); dw1 := (3, 100000)
  m_w0 := (23, 25); m_w1 := (1137, 1000)
  ew0 := (1, 2000); ew1 := (1, 1250)
  sg_re := (1041, 1000); st_re := (29, 50)
  sg_mag := (533, 500); st_mag := (653, 1000)
  res_g := (11, 100000); res_t := (1, 25000)
  ddg := (3, 50000); ddt := (3, 100000)
  eg := (1, 2500); et := (11, 10000)
  a00 := (271, 500); a01 := (73, 125); a02 := (121, 200); a03 := (0, 1)
  a10 := (73, 125); a11 := (271, 500); a12 := (0, 1); a13 := (121, 200)
  a20 := (121, 200); a21 := (0, 1); a22 := (271, 500); a23 := (73, 125)
  a30 := (0, 1); a31 := (121, 200); a32 := (73, 125); a33 := (271, 500)
  ey00 := (23, 10000); ey01 := (19, 10000); ey02 := (19, 10000); ey03 := (11, 10000)
  eyB0 := (3, 1250); eyB1 := (19, 10000); eyB2 := (1, 500); eyB3 := (3, 2500)

lemma m7_sphC14_ok : m7_checkCertZ m7_sphC14 true = true := by decide

def m7_sphC15 : M7CertZ where
  x0 := (-47, 100); x1 := (-7, 25); y0 := (-24, 25); y1 := (-4413, 5000)
  uc := ((-3, 8), (-29, 32)); r_q := (273, 2500); sgn := -1; permIdx := 9
  c00 := ((-1, 2), (-1, 48)); c01 := ((-29, 48), (29, 48)); c10 := ((827, 1392), (437, 696));
  c11 := ((-25, 48), (1, 16))
  sg := ((2071, 2000), (74, 625)); st := ((329, 500), (-943, 5000))
  w0 := ((-1853, 2000), (157, 1250)); w1 := ((-10583, 10000), (-2453, 10000))
  dg := ((-167, 2500), (-53, 2500)); dt := ((-59, 1250), (1787, 10000))
  m_p0 := (151, 1000); m_p1 := (243, 1000)
  m_dp0 := (73, 500); m_dp1 := (269, 1000)
  dw0 := (1, 20000); dw1 := (1, 25000)
  m_w0 := (187, 200); m_w1 := (1087, 1000)
  ew0 := (9, 10000); ew1 := (3, 2000)
  sg_re := (253, 250); st_re := (151, 250)
  sg_mag := (521, 500); st_mag := (171, 250)
  res_g := (3, 25000); res_t := (7, 100000)
  ddg := (7, 100000); ddt := (1, 20000)
  eg := (3, 5000); et := (19, 10000)
  a00 := (511, 1000); a01 := (617, 1000); a02 := (3, 5); a03 := (43, 1000)
  a10 := (617, 1000); a11 := (511, 1000); a12 := (43, 1000); a13 := (3, 5)
  a20 := (3, 5); a21 := (43, 1000); a22 := (511, 1000); a23 := (617, 1000)
  a30 := (43, 1000); a31 := (3, 5); a32 := (617, 1000); a33 := (511, 1000)
  ey00 := (9, 2500); ey01 := (2, 625); ey02 := (31, 10000); ey03 := (9, 5000)
  eyB0 := (37, 10000); eyB1 := (2, 625); eyB2 := (2, 625); eyB3 := (9, 5000)

lemma m7_sphC15_ok : m7_checkCertZ m7_sphC15 true = true := by decide

def m7_sphC16 : M7CertZ where
  x0 := (-7, 25); x1 := (-1, 25); y0 := (-1249, 1250); y1 := (-24, 25)
  uc := ((-5, 32), (-31, 32)); r_q := (51, 400); sgn := -1; permIdx := 9
  c00 := ((-23, 48), (1, 48)); c01 := ((-5, 8), (29, 48));
  c10 := ((52583, 83568), (52165, 83568)); c11 := ((-23, 48), (0, 1))
  sg := ((2513, 2500), (117, 1000)); st := ((6989, 10000), (-1909, 10000))
  w0 := ((-1901, 2000), (373, 2500)); w1 := ((-623, 625), (-147, 625))
  dg := ((-597, 10000), (-43, 2000)); dt := ((-327, 10000), (433, 2500))
  m_p0 := (161, 1000); m_p1 := (233, 1000)
  m_dp0 := (167, 1000); m_dp1 := (251, 1000)
  dw0 := (7, 100000); dw1 := (1, 25000)
  m_w0 := (963, 1000); m_w1 := (41, 40)
  ew0 := (13, 10000); ew1 := (9, 5000)
  sg_re := (49, 50); st_re := (321, 500)
  sg_mag := (1011, 1000); st_mag := (181, 250)
  res_g := (7, 100000); res_t := (1, 10000)
  ddg := (1, 25000); ddt := (1, 50000)
  eg := (7, 10000); et := (23, 10000)
  a00 := (12, 25); a01 := (123, 200); a02 := (157, 250); a03 := (11, 1000)
  a10 := (123, 200); a11 := (12, 25); a12 := (11, 1000); a13 := (157, 250)
  a20 := (157, 250); a21 := (11, 1000); a22 := (12, 25); a23 := (123, 200)
  a30 := (11, 1000); a31 := (157, 250); a32 := (123, 200); a33 := (12, 25)
  ey00 := (41, 10000); ey01 := (37, 10000); ey02 := (37, 10000); ey03 := (19, 10000)
  eyB0 := (21, 5000); eyB1 := (19, 5000); eyB2 := (19, 5000); eyB3 := (1, 500)

lemma m7_sphC16_ok : m7_checkCertZ m7_sphC16 true = true := by decide

def m7_sphC17 : M7CertZ where
  x0 := (-1, 25); x1 := (21, 100); y0 := (-1, 1); y1 := (-9777, 10000)
  uc := ((3, 32), (-1, 1)); r_q := (339, 2500); sgn := 1; permIdx := 9
  c00 := ((11, 24), (0, 1)); c01 := ((-31, 48), (5, 8)); c10 := ((9297, 14888), (3539, 5583));
  c11 := ((7, 16), (-1, 24))
  sg := ((9759, 10000), (1099, 10000)); st := ((7429, 10000), (-19, 100))
  w0 := ((-9859, 10000), (7, 40)); w1 := ((-9403, 10000), (-1073, 5000))
  dg := ((-131, 2500), (-207, 10000)); dt := ((-183, 10000), (431, 2500))
  m_p0 := (22, 125); m_p1 := (57, 250)
  m_dp0 := (189, 1000); m_dp1 := (23, 100)
  dw0 := (3, 50000); dw1 := (1, 50000)
  m_w0 := (501, 500); m_w1 := (193, 200)
  ew0 := (1, 625); ew1 := (17, 10000)
  sg_re := (953, 1000); st_re := (687, 1000)
  sg_mag := (491, 500); st_mag := (383, 500)
  res_g := (1, 10000); res_t := (3, 50000)
  ddg := (1, 25000); ddt := (9, 100000)
  eg := (7, 10000); et := (3, 1250)
  a00 := (449, 1000); a01 := (63, 100); a02 := (159, 250); a03 := (3, 125)
  a10 := (63, 100); a11 := (449, 1000); a12 := (3, 125); a13 := (159, 250)
  a20 := (159, 250); a21 := (3, 125); a22 := (449, 1000); a23 := (63, 100)
  a30 := (3, 125); a31 := (159, 250); a32 := (63, 100); a33 := (449, 1000)
  ey00 := (41, 10000); ey01 := (19, 5000); ey02 := (39, 10000); ey03 := (1, 500)
  eyB0 := (21, 5000); eyB1 := (39, 10000); eyB2 := (1, 250); eyB3 := (21, 10000)

lemma m7_sphC17_ok : m7_checkCertZ m7_sphC17 true = true := by decide

def m7_sphC18 : M7CertZ where
  x0 := (21, 100); x1 := (11, 25); y0 := (-4889, 5000); y1 := (-8979, 10000)
  uc := ((5, 16), (-15, 16)); r_q := (669, 5000); sgn := 1; permIdx := 9
  c00 := ((5, 12), (1, 16)); c01 := ((-31, 48), (31, 48)); c10 := ((959, 1488), (313, 496));
  c11 := ((5, 12), (-1, 24))
  sg := ((4783, 5000), (953, 10000)); st := ((1951, 2500), (-1761, 10000))
  w0 := ((-10309, 10000), (1837, 10000)); w1 := ((-453, 500), (-114, 625))
  dg := ((-47, 1000), (-89, 5000)); dt := ((-17, 2000), (89, 500))
  m_p0 := (183, 1000); m_p1 := (107, 500)
  m_dp0 := (103, 500); m_dp1 := (21, 100)
  dw0 := (1, 20000); dw1 := (3, 50000)
  m_w0 := (131, 125); m_w1 := (37, 40)
  ew0 := (17, 10000); ew1 := (3, 2000)
  sg_re := (937, 1000); st_re := (73, 100)
  sg_mag := (961, 1000); st_mag := (4, 5)
  res_g := (1, 12500); res_t := (13, 100000)
  ddg := (3, 100000); ddt := (7, 100000)
  eg := (3, 5000); et := (23, 10000)
  a00 := (417, 1000); a01 := (639, 1000); a02 := (323, 500); a03 := (53, 1000)
  a10 := (639, 1000); a11 := (417, 1000); a12 := (53, 1000); a13 := (323, 500)
  a20 := (323, 500); a21 := (53, 1000); a22 := (417, 1000); a23 := (639, 1000)
  a30 := (53, 1000); a31 := (323, 500); a32 := (639, 1000); a33 := (417, 1000)
  ey00 := (9, 2500); ey01 := (37, 10000); ey02 := (37, 10000); ey03 := (19, 10000)
  eyB0 := (37, 10000); eyB1 := (37, 10000); eyB2 := (19, 5000); eyB3 := (1, 500)

lemma m7_sphC18_ok : m7_checkCertZ m7_sphC18 true = true := by decide

def m7_sphC19 : M7CertZ where
  x0 := (11, 25); x1 := (59, 100); y0 := (-449, 500); y1 := (-4037, 5000)
  uc := ((1, 2), (-27, 32)); r_q := (1051, 10000); sgn := 1; permIdx := 1
  c00 := ((-19, 48), (0, 1)); c01 := ((-31, 48), (-31, 48)); c10 := ((1981, 2976), (-635, 992));
  c11 := ((-19, 48), (1, 24))
  sg := ((2357, 2500), (809, 10000)); st := ((8139, 10000), (-1581, 10000))
  w0 := ((-2157, 2000), (453, 2500)); w1 := ((-8823, 10000), (-61, 400))
  dg := ((-427, 10000), (-73, 5000)); dt := ((-13, 5000), (231, 1250))
  m_p0 := (189, 1000); m_p1 := (51, 250)
  m_dp0 := (11, 50); m_dp1 := (191, 1000)
  dw0 := (7, 100000); dw1 := (3, 50000)
  m_w0 := (547, 500); m_w1 := (112, 125)
  ew0 := (3, 2500); ew1 := (9, 10000)
  sg_re := (929, 1000); st_re := (31, 40)
  sg_mag := (473, 500); st_mag := (829, 1000)
  res_g := (3, 50000); res_t := (13, 100000)
  ddg := (1, 25000); ddt := (1, 12500)
  eg := (1, 2500); et := (3, 2000)
  a00 := (397, 1000); a01 := (161, 250); a02 := (82, 125); a03 := (21, 1000)
  a10 := (161, 250); a11 := (397, 1000); a12 := (21, 1000); a13 := (82, 125)
  a20 := (82, 125); a21 := (21, 1000); a22 := (397, 1000); a23 := (161, 250)
  a30 := (21, 1000); a31 := (82, 125); a32 := (161, 250); a33 := (397, 1000)
  ey00 := (3, 1250); ey01 := (3, 1250); ey02 := (1, 400); ey03 := (13, 10000)
  eyB0 := (1, 400); eyB1 := (1, 400); eyB2 := (1, 400); eyB3 := (13, 10000)

lemma m7_sphC19_ok : m7_checkCertZ m7_sphC19 true = true := by decide

def m7_sphC20 : M7CertZ where
  x0 := (59, 100); x1 := (71, 100); y0 := (-323, 400); y1 := (-3521, 5000)
  uc := ((21, 32), (-3, 4)); r_q := (439, 5000); sgn := -1; permIdx := 6
  c00 := ((-3, 8), (0, 1)); c01 := ((-31, 48), (-31, 48)); c10 := ((165, 248), (-165, 248));
  c11 := ((-3, 8), (0, 1))
  sg := ((373, 400), (691, 10000)); st := ((527, 625), (-1403, 10000))
  w0 := ((-2809, 2500), (861, 5000)); w1 := ((-8647, 10000), (-161, 1250))
  dg := ((-49, 1250), (-117, 10000)); dt := ((1, 2500), (239, 1250))
  m_p0 := (199, 1000); m_p1 := (1, 5)
  m_dp0 := (233, 1000); m_dp1 := (22, 125)
  dw0 := (1, 20000); dw1 := (1, 25000)
  m_w0 := (1137, 1000); m_w1 := (7, 8)
  ew0 := (1, 1000); ew1 := (7, 10000)
  sg_re := (461, 500); st_re := (203, 250)
  sg_mag := (187, 200); st_mag := (427, 500)
  res_g := (11, 100000); res_t := (3, 50000)
  ddg := (1, 100000); ddt := (9, 100000)
  eg := (1, 2500); et := (3, 2500)
  a00 := (3, 8); a01 := (82, 125); a02 := (82, 125); a03 := (0, 1)
  a10 := (82, 125); a11 := (3, 8); a12 := (0, 1); a13 := (82, 125)
  a20 := (82, 125); a21 := (0, 1); a22 := (3, 8); a23 := (82, 125)
  a30 := (0, 1); a31 := (82, 125); a32 := (82, 125); a33 := (3, 8)
  ey00 := (21, 10000); ey01 := (1, 500); ey02 := (1, 500); ey03 := (3, 2500)
  eyB0 := (11, 5000); eyB1 := (21, 10000); eyB2 := (21, 10000); eyB3 := (13, 10000)

lemma m7_sphC20_ok : m7_checkCertZ m7_sphC20 true = true := by decide

def m7_sphC21 : M7CertZ where
  x0 := (-8147, 10000); x1 := (-3521, 5000); y0 := (-71, 100); y1 := (-29, 50)
  uc := ((-3, 4), (-21, 32)); r_q := (1001, 10000); sgn := 1; permIdx := 3
  c00 := ((-7, 12), (0, 1)); c01 := ((-7, 12), (9, 16)); c10 := ((10451, 18156), (2614, 4539));
  c11 := ((-7, 12), (1, 48))
  sg := ((11, 10), (119, 1250)); st := ((1141, 2000), (-407, 2500))
  w0 := ((-1799, 2000), (81, 1000)); w1 := ((-1201, 1000), (-419, 2000))
  dg := ((-811, 10000), (-151, 10000)); dt := ((-729, 10000), (2119, 10000))
  m_p0 := (17, 125); m_p1 := (263, 1000)
  m_dp0 := (107, 1000); m_dp1 := (299, 1000)
  dw0 := (1, 25000); dw1 := (1, 20000)
  m_w0 := (113, 125); m_w1 := (61, 50)
  ew0 := (7, 10000); ew1 := (1, 625)
  sg_re := (539, 500); st_re := (519, 1000)
  sg_mag := (138, 125); st_mag := (593, 1000)
  res_g := (9, 100000); res_t := (1, 25000)
  ddg := (1, 25000); ddt := (7, 100000)
  eg := (3, 5000); et := (21, 10000)
  a00 := (73, 125); a01 := (57, 100); a02 := (29, 50); a03 := (11, 1000)
  a10 := (57, 100); a11 := (73, 125); a12 := (11, 1000); a13 := (29, 50)
  a20 := (29, 50); a21 := (11, 1000); a22 := (73, 125); a23 := (57, 100)
  a30 := (11, 1000); a31 := (29, 50); a32 := (57, 100); a33 := (73, 125)
  ey00 := (1, 250); ey01 := (33, 10000); ey02 := (33, 10000); ey03 := (1, 625)
  eyB0 := (41, 10000); eyB1 := (33, 10000); eyB2 := (17, 5000); eyB3 := (1, 625)

lemma m7_sphC21_ok : m7_checkCertZ m7_sphC21 true = true := by decide

def m7_sphC22 : M7CertZ where
  x0 := (-9029, 10000); x1 := (-4073, 5000); y0 := (-29, 50); y1 := (-43, 100)
  uc := ((-27, 32), (-1, 2)); r_q := (199, 2000); sgn := 1; permIdx := 1
  c00 := ((-29, 48), (1, 48)); c01 := ((-9, 16), (-9, 16)); c10 := ((731, 1296), (-731, 1296));
  c11 := ((-29, 48), (-1, 48))
  sg := ((2239, 2000), (179, 2500)); st := ((2691, 5000), (-1347, 10000))
  w0 := ((-2239, 2500), (649, 10000)); w1 := ((-6241, 5000), (-801, 5000))
  dg := ((-427, 5000), (-97, 10000)); dt := ((-723, 10000), (471, 2000))
  m_p0 := (13, 100); m_p1 := (263, 1000)
  m_dp0 := (12, 125); m_dp1 := (307, 1000)
  dw0 := (1, 100000); dw1 := (3, 100000)
  m_w0 := (449, 500); m_w1 := (1259, 1000)
  ew0 := (3, 5000); ew1 := (17, 10000)
  sg_re := (1099, 1000); st_re := (123, 250)
  sg_mag := (1121, 1000); st_mag := (277, 500)
  res_g := (13, 100000); res_t := (1, 50000)
  ddg := (3, 50000); ddt := (7, 100000)
  eg := (3, 5000); et := (11, 5000)
  a00 := (121, 200); a01 := (141, 250); a02 := (141, 250); a03 := (21, 1000)
  a10 := (141, 250); a11 := (121, 200); a12 := (21, 1000); a13 := (141, 250)
  a20 := (141, 250); a21 := (21, 1000); a22 := (121, 200); a23 := (141, 250)
  a30 := (21, 1000); a31 := (141, 250); a32 := (141, 250); a33 := (121, 200)
  ey00 := (21, 5000); ey01 := (17, 5000); ey02 := (17, 5000); ey03 := (1, 625)
  eyB0 := (43, 10000); eyB1 := (7, 2000); eyB2 := (7, 2000); eyB3 := (17, 10000)

lemma m7_sphC22_ok : m7_checkCertZ m7_sphC22 true = true := by decide

def m7_sphC23 : M7CertZ where
  x0 := (-1951, 2000); x1 := (-2257, 2500); y0 := (-43, 100); y1 := (-11, 50)
  uc := ((-15, 16), (-5, 16)); r_q := (247, 2000); sgn := 1; permIdx := 9
  c00 := ((5, 8), (-1, 48)); c01 := ((-13, 24), (13, 24)); c10 := ((1403, 2496), (1403, 2496));
  c11 := ((5, 8), (1, 48))
  sg := ((5691, 5000), (399, 10000)); st := ((251, 500), (-47, 500))
  w0 := ((-4451, 5000), (489, 10000)); w1 := ((-12939, 10000), (-909, 10000))
  dg := ((-179, 2000), (-13, 5000)); dt := ((-303, 5000), (2673, 10000))
  m_p0 := (16, 125); m_p1 := (27, 100)
  m_dp0 := (43, 500); m_dp1 := (63, 200)
  dw0 := (1, 25000); dw1 := (3, 50000)
  m_w0 := (223, 250); m_w1 := (649, 500)
  ew0 := (9, 10000); ew1 := (13, 5000)
  sg_re := (1113, 1000); st_re := (227, 500)
  sg_mag := (569, 500); st_mag := (51, 100)
  res_g := (1, 12500); res_t := (9, 100000)
  ddg := (1, 25000); ddt := (1, 20000)
  eg := (9, 10000); et := (39, 10000)
  a00 := (5, 8); a01 := (69, 125); a02 := (69, 125); a03 := (21, 1000)
  a10 := (69, 125); a11 := (5, 8); a12 := (21, 1000); a13 := (69, 125)
  a20 := (69, 125); a21 := (21, 1000); a22 := (5, 8); a23 := (69, 125)
  a30 := (21, 1000); a31 := (69, 125); a32 := (69, 125); a33 := (5, 8)
  ey00 := (7, 1000); ey01 := (7, 1250); ey02 := (7, 1250); ey03 := (23, 10000)
  eyB0 := (71, 10000); eyB1 := (57, 10000); eyB2 := (57, 10000); eyB3 := (3, 1250)

lemma m7_sphC23_ok : m7_checkCertZ m7_sphC23 true = true := by decide

def m7_sphC24 : M7CertZ where
  x0 := (-1, 1); x1 := (-4877, 5000); y0 := (-11, 50); y1 := (2, 25)
  uc := ((-1, 1), (-1, 16)); r_q := (319, 2000); sgn := -1; permIdx := 8
  c00 := ((0, 1), (0, 1)); c01 := ((17, 48), (-15, 16)); c10 := ((-408, 1157), (-1080, 1157));
  c11 := ((0, 1), (0, 1))
  sg := ((2871, 2500), (-57, 10000)); st := ((4741, 10000), (-257, 10000))
  w0 := ((-1767, 2000), (309, 10000)); w1 := ((-13187, 10000), (33, 2500))
  dg := ((-459, 5000), (3, 400)); dt := ((-17, 1000), (371, 1250))
  m_p0 := (129, 1000); m_p1 := (277, 1000)
  m_dp0 := (21, 250); m_dp1 := (321, 1000)
  dw0 := (3, 50000); dw1 := (1, 50000)
  m_w0 := (177, 200); m_w1 := (1319, 1000)
  ew0 := (7, 5000); ew1 := (11, 2500)
  sg_re := (279, 250); st_re := (209, 500)
  sg_mag := (287, 250); st_mag := (237, 500)
  res_g := (3, 20000); res_t := (1, 12500)
  ddg := (3, 50000); ddt := (1, 25000)
  eg := (7, 5000); et := (73, 10000)
  a00 := (0, 1); a01 := (117, 125); a02 := (177, 500); a03 := (0, 1)
  a10 := (117, 125); a11 := (0, 1); a12 := (0, 1); a13 := (177, 500)
  a20 := (177, 500); a21 := (0, 1); a22 := (0, 1); a23 := (117, 125)
  a30 := (0, 1); a31 := (177, 500); a32 := (117, 125); a33 := (0, 1)
  ey00 := (19, 5000); ey01 := (69, 5000); ey02 := (53, 10000); ey03 := (19, 5000)
  eyB0 := (39, 10000); eyB1 := (139, 10000); eyB2 := (53, 10000); eyB3 := (39, 10000)

lemma m7_sphC24_ok : m7_checkCertZ m7_sphC24 true = true := by decide

def m7_sphC25 : M7CertZ where
  x0 := (-623, 625); x1 := (-9249, 10000); y0 := (2, 25); y1 := (19, 50)
  uc := ((-31, 32), (7, 32)); r_q := (209, 1250); sgn := -1; permIdx := 0
  c00 := ((0, 1), (0, 1)); c01 := ((-23, 24), (-5, 16)); c10 := ((2208, 2341), (-720, 2341));
  c11 := ((0, 1), (0, 1))
  sg := ((5677, 5000), (-559, 10000)); st := ((4869, 10000), (553, 10000))
  w0 := ((-877, 1000), (6, 625)); w1 := ((-12859, 10000), (127, 1000))
  dg := ((-893, 10000), (37, 2000)); dt := ((41, 1000), (1383, 5000))
  m_p0 := (33, 250); m_p1 := (11, 40)
  m_dp0 := (97, 1000); m_dp1 := (161, 500)
  dw0 := (1, 50000); dw1 := (3, 100000)
  m_w0 := (439, 500); m_w1 := (1293, 1000)
  ew0 := (3, 2000); ew1 := (3, 625)
  sg_re := (11, 10); st_re := (17, 40)
  sg_mag := (142, 125); st_mag := (49, 100)
  res_g := (13, 100000); res_t := (7, 100000)
  ddg := (3, 50000); ddt := (3, 100000)
  eg := (3, 2000); et := (77, 10000)
  a00 := (0, 1); a01 := (311, 1000); a02 := (951, 1000); a03 := (0, 1)
  a10 := (311, 1000); a11 := (0, 1); a12 := (0, 1); a13 := (951, 1000)
  a20 := (951, 1000); a21 := (0, 1); a22 := (0, 1); a23 := (311, 1000)
  a30 := (0, 1); a31 := (951, 1000); a32 := (311, 1000); a33 := (0, 1)
  ey00 := (39, 10000); ey01 := (49, 10000); ey02 := (37, 2500); ey03 := (39, 10000)
  eyB0 := (1, 250); eyB1 := (1, 200); eyB2 := (149, 10000); eyB3 := (41, 10000)

lemma m7_sphC25_ok : m7_checkCertZ m7_sphC25 true = true := by decide

def m7_sphC26 : M7CertZ where
  x0 := (-37, 40); x1 := (-1553, 2000); y0 := (19, 50); y1 := (63, 100)
  uc := ((-27, 32), (1, 2)); r_q := (767, 5000); sgn := 1; permIdx := 2
  c00 := ((0, 1), (0, 1)); c01 := ((-23, 24), (13, 48)); c10 := ((2208, 2285), (624, 2285));
  c11 := ((0, 1), (0, 1))
  sg := ((11007, 10000), (-123, 1250)); st := ((2667, 5000), (149, 1250))
  w0 := ((-1089, 1250), (-189, 10000)); w1 := ((-12019, 10000), (1083, 5000))
  dg := ((-823, 10000), (141, 5000)); dt := ((61, 1000), (1133, 5000))
  m_p0 := (7, 50); m_p1 := (67, 250)
  m_dp0 := (121, 1000); m_dp1 := (63, 200)
  dw0 := (3, 100000); dw1 := (1, 25000)
  m_w0 := (109, 125); m_w1 := (611, 500)
  ew0 := (7, 5000); ew1 := (37, 10000)
  sg_re := (1067, 1000); st_re := (47, 100)
  sg_mag := (221, 200); st_mag := (273, 500)
  res_g := (1, 20000); res_t := (7, 100000)
  ddg := (7, 100000); ddt := (1, 25000)
  eg := (3, 2500); et := (27, 5000)
  a00 := (0, 1); a01 := (34, 125); a02 := (963, 1000); a03 := (0, 1)
  a10 := (34, 125); a11 := (0, 1); a12 := (0, 1); a13 := (963, 1000)
  a20 := (963, 1000); a21 := (0, 1); a22 := (0, 1); a23 := (34, 125)
  a30 := (0, 1); a31 := (963, 1000); a32 := (34, 125); a33 := (0, 1)
  ey00 := (31, 10000); ey01 := (31, 10000); ey02 := (53, 5000); ey03 := (31, 10000)
  eyB0 := (2, 625); eyB1 := (31, 10000); eyB2 := (53, 5000); eyB3 := (2, 625)

lemma m7_sphC26_ok : m7_checkCertZ m7_sphC26 true = true := by decide

def m7_sphC27 : M7CertZ where
  x0 := (-3883, 5000); x1 := (-3521, 5000); y0 := (63, 100); y1 := (71, 100)
  uc := ((-3, 4), (21, 32)); r_q := (707, 10000); sgn := 1; permIdx := 8
  c00 := ((0, 1), (1, 48)); c01 := ((1, 4), (-47, 48)); c10 := ((-576, 2353), (-2256, 2353));
  c11 := ((0, 1), (0, 1))
  sg := ((5381, 5000), (-147, 1250)); st := ((5629, 10000), (147, 1000))
  w0 := ((-4337, 5000), (-389, 10000)); w1 := ((-2861, 2500), (633, 2500))
  dg := ((-387, 5000), (327, 10000)); dt := ((37, 625), (126, 625))
  m_p0 := (149, 1000); m_p1 := (27, 100)
  m_dp0 := (17, 125); m_dp1 := (311, 1000)
  dw0 := (1, 20000); dw1 := (1, 25000)
  m_w0 := (869, 1000); m_w1 := (1173, 1000)
  ew0 := (1, 2000); ew1 := (9, 10000)
  sg_re := (1057, 1000); st_re := (261, 500)
  sg_mag := (541, 500); st_mag := (581, 1000)
  res_g := (9, 100000); res_t := (1, 20000)
  ddg := (1, 25000); ddt := (1, 25000)
  eg := (1, 2500); et := (7, 5000)
  a00 := (11, 1000); a01 := (969, 1000); a02 := (31, 125); a03 := (11, 1000)
  a10 := (969, 1000); a11 := (11, 1000); a12 := (11, 1000); a13 := (31, 125)
  a20 := (31, 125); a21 := (11, 1000); a22 := (11, 1000); a23 := (969, 1000)
  a30 := (11, 1000); a31 := (31, 125); a32 := (969, 1000); a33 := (11, 1000)
  ey00 := (3, 2500); ey01 := (29, 10000); ey02 := (9, 10000); ey03 := (3, 2500)
  eyB0 := (3, 2500); eyB1 := (3, 1000); eyB2 := (9, 10000); eyB3 := (13, 10000)

lemma m7_sphC27_ok : m7_checkCertZ m7_sphC27 true = true := by decide

end QFT
