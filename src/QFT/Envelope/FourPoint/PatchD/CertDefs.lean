import QFT.Envelope.FourPoint.PatchC

open scoped Topology BigOperators
open Geometry

namespace QFT

def qaddR (a b : ZQ) : ZQ :=
  if a.1 == 0 then b else if b.1 == 0 then a
  else if a.2 == b.2 then (if a.1 + b.1 == 0 then (0, 1) else (a.1 + b.1, a.2))
  else qadd a b
def qsubR (a b : ZQ) : ZQ := qaddR a (qneg b)
def qmulR (a b : ZQ) : ZQ :=
  if a.1 == 0 || b.1 == 0 then (0, 1)
  else if a.1 == 1 && a.2 == 1 then b
  else if b.1 == 1 && b.2 == 1 then a
  else qmul a b
def zqAddR (a b : ZQ2) : ZQ2 := (qaddR a.1 b.1, qaddR a.2 b.2)
def zqSubR (a b : ZQ2) : ZQ2 := (qsubR a.1 b.1, qsubR a.2 b.2)
def zqScaleR (s : ZQ) (a : ZQ2) : ZQ2 := (qmulR s a.1, qmulR s a.2)
def zqMulR (a b : ZQ2) : ZQ2 :=
  (qsubR (qmul a.1 b.1) (qmul a.2 b.2), qaddR (qmul a.1 b.2) (qmul a.2 b.1))
def zqNormSqR (a : ZQ2) : ZQ := qaddR (qsq a.1) (qsq a.2)
def zqL1R (a : ZQ2) : ZQ := qaddR (qabs a.1) (qabs a.2)

def expT4ZR (z : ZQ2) : ZQ2 :=
  let z2 := zqMulR z z
  let z3 := zqMulR z2 z
  let z4 := zqMulR z3 z
  zqAddR ((1, 1), (0, 1))
    (zqAddR z (zqAddR (zqScaleR (1, 2) z2) (zqAddR (zqScaleR (1, 6) z3) (zqScaleR (1, 24) z4))))

def lLeftZR (c00 c01 c10 c11 : ZQ2) (v : ZQ4) : ZQ4 :=
  let (v0, v1, v2, v3) := v
  let x00 := zqAddR v0 v3
  let x01 := zqSubR v1 (zqMulR v2 ((0, 1), (1, 1)))
  let x10 := zqAddR v1 (zqMulR v2 ((0, 1), (1, 1)))
  let x11 := zqSubR v0 v3
  let y00 := zqAddR (zqMulR c00 x00) (zqMulR c01 x10)
  let y01 := zqAddR (zqMulR c00 x01) (zqMulR c01 x11)
  let y10 := zqAddR (zqMulR c10 x00) (zqMulR c11 x10)
  let y11 := zqAddR (zqMulR c10 x01) (zqMulR c11 x11)
  (zqScaleR (1, 2) (zqAddR y00 y11), zqScaleR (1, 2) (zqAddR y01 y10),
   zqMulR ((0, 1), (1, 2)) (zqSubR y01 y10), zqScaleR (1, 2) (zqSubR y00 y11))

def imNegZR (v : ZQ4) : ZV4 := (qneg v.1.2, qneg v.2.1.2, qneg v.2.2.1.2, qneg v.2.2.2.2)
def zq4SubR (a b : ZQ4) : ZQ4 :=
  (zqSubR a.1 b.1, zqSubR a.2.1 b.2.1, zqSubR a.2.2.1 b.2.2.1, zqSubR a.2.2.2 b.2.2.2)
def zq4MulPhR (ph : ZQ2) (v : ZQ4) : ZQ4 :=
  (zqMulR ph v.1, zqMulR ph v.2.1, zqMulR ph v.2.2.1, zqMulR ph v.2.2.2)

def m9_omega_Q : ZQ2 := ((-1, 2), (34641, 40000))
def m9_omega2_Q : ZQ2 := ((-1, 2), (-34641, 40000))
def m9_eps_omega_Z : ZQ := (1, 1000000)
def m9_c1_Z : ZQ2 := ((-57, 100), (1, 100))
def m9_c2_Z : ZQ2 := ((-27, 50), (13, 100))
def m9_c3_Z : ZQ2 := ((9, 50), (-33, 100))
def m9_c4_Z : ZQ2 := ((-3, 50), (17, 200))
def m9_c4_ub_Z : ZQ := (21, 200)

def m9_ph0_Z : ZQ2 := ((1, 1), (0, 1))
def m9_eps_ph0_Z : ZQ := (0, 1)
def m9_ph1_Z : ZQ2 := ((98849, 100000), (15126, 100000))
def m9_eps_ph1_Z : ZQ := (1, 10000)
def m9_ph2_Z : ZQ2 := ((95424, 100000), (29904, 100000))
def m9_eps_ph2_Z : ZQ := (1, 10000)
def m9_ph3_Z : ZQ2 := ((89803, 100000), (43994, 100000))
def m9_eps_ph3_Z : ZQ := (1, 10000)

def perm24Fn : Fin 24 → Fin 4 → Fin 4
  | 0 => mk4 0 1 2 3 | 1 => mk4 0 1 3 2 | 2 => mk4 0 2 1 3 | 3 => mk4 0 2 3 1
  | 4 => mk4 0 3 1 2 | 5 => mk4 0 3 2 1 | 6 => mk4 1 0 2 3 | 7 => mk4 1 2 0 3
  | 8 => mk4 1 3 0 2 | 9 => mk4 2 0 1 3 | 10 => mk4 2 1 0 3 | 11 => mk4 3 0 1 2
  | 12 => mk4 1 0 3 2 | 13 => mk4 1 2 3 0 | 14 => mk4 1 3 2 0 | 15 => mk4 2 0 3 1
  | 16 => mk4 2 1 3 0 | 17 => mk4 2 3 0 1 | 18 => mk4 2 3 1 0 | 19 => mk4 3 0 2 1
  | 20 => mk4 3 1 0 2 | 21 => mk4 3 1 2 0 | 22 => mk4 3 2 0 1 | _ => mk4 3 2 1 0

structure M9CertZ where
  (x0 x1 y0 y1 : ZQ)
  (uc : ZQ2)
  (r_q m_u : ZQ)
  (u1 u2 : ZQ2)
  (du1 du2 : ZQ)
  (sgn : ℤ)
  (permIdx : Fin 24)
  (c00 c01 c10 c11 : ZQ2)
  (pa pb pc dpa dpb dpc : ZQ2)
  (dpa_q dpb_q dpc_q ddpa_q ddpb_q ddpc_q : ZQ)
  (m_pa m_pb m_pc m_dpa m_dpb m_dpc m_dpb_raw m_dpc_raw : ZQ)
  (e1a e1b e1c : ZQ2)
  (de1a de1b de1c m_e1a m_e1b m_e1c : ZQ)
  (e2a e2b e2c : ZQ2)
  (de2a de2b de2c m_e2a m_e2b m_e2c : ZQ)
  (e4a e4b e4c : ZQ2)
  (de4a de4b de4c m_e4a m_e4b m_e4c : ZQ)
  (wa wb wc : ZQ2)
  (dwa dwb dwc m_wa m_wb m_wc ewa ewb ewc ew_sum : ZQ)
  (m_dsa m_dsb m_dsc : ZQ)
  (sa sb sc da db dc : ZQ2)
  (sa_re sb_re sc_re sa_mag sb_mag sc_mag : ZQ)
  (res_a res_b res_c dda ddb ddc ea eb ec : ZQ)
  (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : ZQ)
  (ey00 ey01 ey02 ey03 : ZQ)
  (eyB0 eyB1 eyB2 eyB3 : ZQ)

def m9_aCol (c : M9CertZ) : Fin 4 → Fin 4 → ZQ
  | 0, 0 => c.a00 | 0, 1 => c.a01 | 0, 2 => c.a02 | 0, 3 => c.a03
  | 1, 0 => c.a10 | 1, 1 => c.a11 | 1, 2 => c.a12 | 1, 3 => c.a13
  | 2, 0 => c.a20 | 2, 1 => c.a21 | 2, 2 => c.a22 | 2, 3 => c.a23
  | 3, 0 => c.a30 | 3, 1 => c.a31 | 3, 2 => c.a32 | 3, 3 => c.a33

def m9_zVecRawZ (a b c : ZQ2) (sgn : ℤ) : Fin 4 → ZQ4
  | 0 => let cs := if sgn == 1 then c else zqNeg c; (((0, 1), (0, 1)), a, b, cs)
  | 1 => let cs := if sgn == 1 then c else zqNeg c; (((0, 1), (0, 1)), a, zqNeg b, zqNeg cs)
  | 2 => let cs := if sgn == 1 then c else zqNeg c; (((0, 1), (0, 1)), zqNeg a, b, zqNeg cs)
  | 3 => let cs := if sgn == 1 then c else zqNeg c; (((0, 1), (0, 1)), zqNeg a, zqNeg b, cs)

def m9_zDiffZ (c : M9CertZ) (a b cv : ZQ2) (j : Fin 3) : ZQ4 :=
  let zr := m9_zVecRawZ a b cv c.sgn
  let p := perm24Fn c.permIdx
  zq4SubR (zr (p ⟨j.val, by omega⟩)) (zr (p ⟨j.val + 1, by omega⟩))

def m9_poly4Eval (z : ZQ2) : ZQ2 × ZQ2 × ZQ2 × ZQ2 :=
  let z2 := zqMulR z z
  let z3 := zqMulR z2 z
  let z4 := zqMulR z3 z
  let p :=
    zqAddR (zqMulR m9_c1_Z z) (zqAddR (zqMulR m9_c2_Z z2) (zqAddR (zqMulR m9_c3_Z z3) (zqMulR
      m9_c4_Z z4)))
  let dp := zqAddR m9_c1_Z (zqAddR (zqScaleR (2, 1) (zqMulR m9_c2_Z z))
    (zqAddR (zqScaleR (3, 1) (zqMulR m9_c3_Z z2)) (zqScaleR (4, 1) (zqMulR m9_c4_Z z3))))
  let q2 := zqAddR m9_c2_Z (zqAddR (zqScaleR (3, 1) (zqMulR m9_c3_Z z)) (zqScaleR (6,
    1) (zqMulR m9_c4_Z z2)))
  let q3 := zqAddR m9_c3_Z (zqScaleR (4, 1) (zqMulR m9_c4_Z z))
  (p, dp, q2, q3)

def m9_checkOneExp (r_q rk extra_rot : ZQ) (p_ex dp_ex q2 q3 p dp : ZQ2)
    (dp_q ddp_q m_p m_dp : ZQ)
    (e1 e2 e4 w : ZQ2) (de1 m_e1 de2 m_e2 de4 m_e4 dw m_w ew : ZQ) : Bool :=
  let r2 := qmulR rk rk
  let rem := qaddR (zqL1R q2) (qmulR (qaddR (zqL1R q3) (qmulR m9_c4_ub_Z rk)) rk)
  let delta_p := qaddR dp_q (qaddR (qmulR ddp_q r_q) (qaddR (qmulR rem r2) extra_rot))
  let B := qaddR (qmulR m_dp r_q) delta_p
  let qk := zqScaleR (1, 8) p
  let e1_ex := expT4ZR qk
  let e2_ex := zqMulR e1 e1
  let e4_ex := zqMulR e2 e2
  let w_ex := zqNeg (zqMulR e4 e4)
  let mw := qmulR (1, 8) m_p
  let eta1 := qaddR (qmulR (1, 100) (qpow5 mw)) de1
  let eta2 := qaddR (qmulR eta1 (qaddR (qmulR (2, 1) m_e1) eta1)) de2
  let eta4 := qaddR (qmulR eta2 (qaddR (qmulR (2, 1) m_e2) eta2)) de4
  let dexp := qmulR eta4 (qaddR (qmulR (2, 1) m_e4) eta4)
  let E := qaddR m_w (qaddR dw dexp)
  let ew_lhs := qaddR (qmulR (qaddR dw dexp) (qaddR (1, 1) (qmulR m_dp r_q)))
    (qmulR E (qaddR delta_p (qmulR (3, 4) (qmulR B B))))
  qle (zqNormSqR (zqSubR p_ex p)) (qsq dp_q) &&
  qle (zqNormSqR (zqSubR dp_ex dp)) (qsq ddp_q) &&
  qle (zqNormSqR p) (qsq m_p) && qle (zqNormSqR dp) (qsq m_dp) &&
  qle m_p (8, 1) && qle B (1, 1) &&
  qle (zqNormSqR (zqSubR e1_ex e1)) (qsq de1) && qle (zqNormSqR e1) (qsq m_e1) &&
  qle (zqNormSqR (zqSubR e2_ex e2)) (qsq de2) && qle (zqNormSqR e2) (qsq m_e2) &&
  qle (zqNormSqR (zqSubR e4_ex e4)) (qsq de4) && qle (zqNormSqR e4) (qsq m_e4) &&
  qle (zqNormSqR (zqSubR w_ex w)) (qsq dw) && qle (zqNormSqR w) (qsq m_w) &&
  qle ew_lhs ew

def m9_checkOneSqrt (r_q ew_sum : ZQ) (s_q ds_num : ZQ2) (m_ds : ZQ)
    (s ds : ZQ2) (s_re s_mag res dds es : ZQ) : Bool :=
  let ds_lin := qmulR m_ds r_q
  let re_lb := qsubR s_q.1 (qaddR ds_lin ew_sum)
  let den := qaddR s_re s.1
  let num := qaddR res (qaddR ds_lin ew_sum)
  let den2 := qmulR den den
  qle (zqNormSqR ds_num) (qsq m_ds) &&
  qlt (0, 1) s.1 && qlt (0, 1) re_lb &&
  qle (qsq s_re) re_lb && qle (qsq s_mag) (zqNormSqR s) &&
  qle (zqNormSqR (zqSubR s_q (zqMulR s s))) (qsq res) &&
  qle (zqNormSqR (zqSubR ds_num (zqMulR (zqScaleR (2, 1) s) ds))) (qsq dds) &&
  qle (qaddR (qmulR (qaddR (qmulR (1, 2) (qaddR res ew_sum)) (qmulR dds r_q)) den2)
             (qmulR (1, 2) (qmulR num num)))
      (qmulR (qmulR es s_mag) den2)

def qnn (a : ZQ) : Bool := qpos a && qle (0, 1) a

def m9_checkPos (c : M9CertZ) : Bool :=
  qpos c.x0 && qpos c.x1 && qpos c.y0 && qpos c.y1 &&
  qpos c.uc.1 && qpos c.uc.2 && qpos c.r_q && qpos c.m_u &&
  qpos c.u1.1 && qpos c.u1.2 && qpos c.u2.1 && qpos c.u2.2 && qnn c.du1 && qnn c.du2 &&
  qpos c.c00.1 && qpos c.c00.2 && qpos c.c01.1 && qpos c.c01.2 &&
  qpos c.c10.1 && qpos c.c10.2 && qpos c.c11.1 && qpos c.c11.2 &&
  qpos c.pa.1 && qpos c.pa.2 && qpos c.pb.1 && qpos c.pb.2 && qpos c.pc.1 && qpos c.pc.2 &&
  qpos c.dpa.1 && qpos c.dpa.2 && qpos c.dpb.1 && qpos c.dpb.2 && qpos c.dpc.1 && qpos c.dpc.2 &&
  qnn c.dpa_q && qnn c.dpb_q && qnn c.dpc_q && qnn c.ddpa_q && qnn c.ddpb_q && qnn c.ddpc_q &&
  qnn c.m_pa && qnn c.m_pb && qnn c.m_pc && qnn c.m_dpa && qnn c.m_dpb && qnn c.m_dpc &&
  qnn c.m_dpb_raw && qnn c.m_dpc_raw &&
  qpos c.e1a.1 && qpos c.e1a.2 && qpos c.e1b.1 && qpos c.e1b.2 && qpos c.e1c.1 && qpos c.e1c.2 &&
  qnn c.de1a && qnn c.de1b && qnn c.de1c && qnn c.m_e1a && qnn c.m_e1b && qnn c.m_e1c &&
  qpos c.e2a.1 && qpos c.e2a.2 && qpos c.e2b.1 && qpos c.e2b.2 && qpos c.e2c.1 && qpos c.e2c.2 &&
  qnn c.de2a && qnn c.de2b && qnn c.de2c && qnn c.m_e2a && qnn c.m_e2b && qnn c.m_e2c &&
  qpos c.e4a.1 && qpos c.e4a.2 && qpos c.e4b.1 && qpos c.e4b.2 && qpos c.e4c.1 && qpos c.e4c.2 &&
  qnn c.de4a && qnn c.de4b && qnn c.de4c && qnn c.m_e4a && qnn c.m_e4b && qnn c.m_e4c &&
  qpos c.wa.1 && qpos c.wa.2 && qpos c.wb.1 && qpos c.wb.2 && qpos c.wc.1 && qpos c.wc.2 &&
  qnn c.dwa && qnn c.dwb && qnn c.dwc && qnn c.m_wa && qnn c.m_wb && qnn c.m_wc &&
  qnn c.ewa && qnn c.ewb && qnn c.ewc && qnn c.ew_sum &&
  qnn c.m_dsa && qnn c.m_dsb && qnn c.m_dsc &&
  qpos c.sa.1 && qpos c.sa.2 && qpos c.sb.1 && qpos c.sb.2 && qpos c.sc.1 && qpos c.sc.2 &&
  qpos c.da.1 && qpos c.da.2 && qpos c.db.1 && qpos c.db.2 && qpos c.dc.1 && qpos c.dc.2 &&
  qpos c.sa_re && qpos c.sb_re && qpos c.sc_re && qpos c.sa_mag && qpos c.sb_mag && qpos c.sc_mag &&
  qnn c.res_a && qnn c.res_b && qnn c.res_c && qnn c.dda && qnn c.ddb && qnn c.ddc &&
  qnn c.ea && qnn c.eb && qnn c.ec &&
  qlt (0, 1) c.r_q && qlt (0, 1) c.m_u && qlt (0, 1) c.sa_re && qlt (0, 1) c.sb_re && qlt (0,
    1) c.sc_re &&
  qlt (0, 1) c.sa_mag && qlt (0, 1) c.sb_mag && qlt (0, 1) c.sc_mag &&
  (c.sgn == 1 || c.sgn == -1) &&
  qle (0, 1) c.ey00 && qle (0, 1) c.ey01 && qle (0, 1) c.ey02 && qle (0, 1) c.ey03 &&
  qle (0, 1) c.eyB0 && qle (0, 1) c.eyB1 && qle (0, 1) c.eyB2 && qle (0, 1) c.eyB3 &&
  qpos c.ey00 && qpos c.ey01 && qpos c.ey02 && qpos c.ey03 &&
  qpos c.eyB0 && qpos c.eyB1 && qpos c.eyB2 && qpos c.eyB3 &&
  qle c.x0 c.x1 && qle c.y0 c.y1

def m9_checkAlg (c : M9CertZ) : Bool :=
  let dx_abs := qmax (qabs (qsubR c.x0 c.uc.1)) (qabs (qsubR c.x1 c.uc.1))
  let dy_abs := qmax (qabs (qsubR c.y0 c.uc.2)) (qabs (qsubR c.y1 c.uc.2))
  let r_sq := qaddR (qsq dx_abs) (qsq dy_abs)
  let r_q_sq := qsq c.r_q
  let r1 := qaddR c.r_q (qaddR (qmulR m9_eps_omega_Z c.m_u) c.du1)
  let r2 := qaddR c.r_q (qaddR (qmulR m9_eps_omega_Z c.m_u) c.du2)
  let (pa_ex, dpa_ex, q2a, q3a) := m9_poly4Eval c.uc
  let (pb_ex, dpb_raw, q2b, q3b) := m9_poly4Eval c.u1
  let (pc_ex, dpc_raw, q2c, q3c) := m9_poly4Eval c.u2
  let dpb_ex := zqMulR m9_omega_Q dpb_raw
  let dpc_ex := zqMulR m9_omega2_Q dpc_raw
  let xrot_b := qmulR c.m_dpb_raw (qaddR (qmulR m9_eps_omega_Z (qaddR c.r_q c.m_u)) c.du1)
  let xrot_c := qmulR c.m_dpc_raw (qaddR (qmulR m9_eps_omega_Z (qaddR c.r_q c.m_u)) c.du2)
  let sa_q := zqScaleR (1, 8) (zqSubR (zqSubR c.wa c.wb) c.wc)
  let sb_q := zqScaleR (1, 8) (zqSubR (zqSubR c.wc c.wa) c.wb)
  let sc_q := zqScaleR (1, 8) (zqSubR (zqSubR c.wb c.wa) c.wc)
  let dwa := zqMulR c.wa c.dpa
  let dwb := zqMulR c.wb c.dpb
  let dwc := zqMulR c.wc c.dpc
  let ds_num_a := zqScaleR (1, 8) (zqSubR (zqSubR dwa dwb) dwc)
  let ds_num_b := zqScaleR (1, 8) (zqSubR (zqSubR dwc dwa) dwb)
  let ds_num_c := zqScaleR (1, 8) (zqSubR (zqSubR dwb dwa) dwc)
  qle r_sq r_q_sq &&
  qle (zqNormSqR c.uc) (qsq c.m_u) &&
  qle (zqNormSqR (zqSubR (zqMulR m9_omega_Q c.uc) c.u1)) (qsq c.du1) &&
  qle (zqNormSqR (zqSubR (zqMulR m9_omega2_Q c.uc) c.u2)) (qsq c.du2) &&
  zqEq (zqSubR (zqMulR c.c00 c.c11) (zqMulR c.c01 c.c10)) ((1, 1), (0, 1)) &&
  qle (zqNormSqR dpb_raw) (qsq c.m_dpb_raw) &&
  qle (zqNormSqR dpc_raw) (qsq c.m_dpc_raw) &&
  m9_checkOneExp c.r_q c.r_q (0, 1) pa_ex dpa_ex q2a q3a c.pa c.dpa c.dpa_q c.ddpa_q c.m_pa c.m_dpa
    c.e1a c.e2a c.e4a c.wa c.de1a c.m_e1a c.de2a c.m_e2a c.de4a c.m_e4a c.dwa c.m_wa c.ewa &&
  m9_checkOneExp c.r_q r1 xrot_b pb_ex dpb_ex q2b q3b c.pb c.dpb c.dpb_q c.ddpb_q c.m_pb c.m_dpb
    c.e1b c.e2b c.e4b c.wb c.de1b c.m_e1b c.de2b c.m_e2b c.de4b c.m_e4b c.dwb c.m_wb c.ewb &&
  m9_checkOneExp c.r_q r2 xrot_c pc_ex dpc_ex q2c q3c c.pc c.dpc c.dpc_q c.ddpc_q c.m_pc c.m_dpc
    c.e1c c.e2c c.e4c c.wc c.de1c c.m_e1c c.de2c c.m_e2c c.de4c c.m_e4c c.dwc c.m_wc c.ewc &&
  qle (qmulR (1, 8) (qaddR c.ewa (qaddR c.ewb c.ewc))) c.ew_sum &&
  m9_checkOneSqrt c.r_q c.ew_sum sa_q ds_num_a c.m_dsa c.sa c.da c.sa_re c.sa_mag c.res_a c.dda
    c.ea &&
  m9_checkOneSqrt c.r_q c.ew_sum sb_q ds_num_b c.m_dsb c.sb c.db c.sb_re c.sb_mag c.res_b c.ddb
    c.eb &&
  m9_checkOneSqrt c.r_q c.ew_sum sc_q ds_num_c c.m_dsc c.sc c.dc c.sc_re c.sc_mag c.res_c c.ddc c.ec

def m9_checkA (c : M9CertZ) : Bool :=
  let e0 : ZQ4 := (((1, 1), (0, 1)), ((0, 1), (0, 1)), ((0, 1), (0, 1)), ((0, 1), (0, 1)))
  let e1 : ZQ4 := (((0, 1), (0, 1)), ((1, 1), (0, 1)), ((0, 1), (0, 1)), ((0, 1), (0, 1)))
  let e2 : ZQ4 := (((0, 1), (0, 1)), ((0, 1), (0, 1)), ((1, 1), (0, 1)), ((0, 1), (0, 1)))
  let e3 : ZQ4 := (((0, 1), (0, 1)), ((0, 1), (0, 1)), ((0, 1), (0, 1)), ((1, 1), (0, 1)))
  let colFn : Fin 4 → ZQ4 := ![e0, e1, e2, e3]
  let rowVal (v : ZQ4) : Fin 4 → ZQ
    | 0 => v.1.2 | 1 => v.2.1.2 | 2 => v.2.2.1.2 | 3 => v.2.2.2.2
  let chkEntry (k r : Fin 4) : Bool :=
    let a_rk := m9_aCol c r k
    let vr := lLeftZR c.c00 c.c01 c.c10 c.c11 (colFn k)
    let vi := lLeftZR c.c00 c.c01 c.c10 c.c11 (zq4MulPhR ((0, 1), (1, 1)) (colFn k))
    qpos a_rk && qle (0, 1) a_rk &&
    qle (qaddR (qsq (rowVal vr r)) (qsq (rowVal vi r))) (qsq a_rk)
  let chkCol (k : Fin 4) : Bool :=
    chkEntry k 0 && chkEntry k 1 && chkEntry k 2 && chkEntry k 3
  chkCol 0 && chkCol 1 && chkCol 2 && chkCol 3

def m9_maxL1 (c : M9CertZ) (comp : Fin 4) : ZQ :=
  let getC (v : ZQ4) : ZQ2 := match comp with | 0 => v.1 | 1 => v.2.1 | 2 => v.2.2.1 | 3 => v.2.2.2
  let t (j : Fin 3) := qaddR (zqL1R (getC (m9_zDiffZ c c.sa c.sb c.sc j)))
    (qmulR c.r_q (zqL1R (getC (m9_zDiffZ c c.da c.db c.dc j))))
  qmax (t 0) (qmax (t 1) (t 2))

def m9_checkErrY (c : M9CertZ) (epsPh : ZQ) (ey : ZV4) : Bool :=
  let d0 := (0, 1)
  let d1 := qaddR (qmulR (2, 1) c.ea) (qmulR epsPh (m9_maxL1 c 1))
  let d2 := qaddR (qmulR (2, 1) c.eb) (qmulR epsPh (m9_maxL1 c 2))
  let d3 := qaddR (qmulR (2, 1) c.ec) (qmulR epsPh (m9_maxL1 c 3))
  let rowB (r : Fin 4) := qaddR (qmulR (m9_aCol c r 0) d0) (qaddR (qmulR (m9_aCol c r 1) d1)
    (qaddR (qmulR (m9_aCol c r 2) d2) (qmulR (m9_aCol c r 3) d3)))
  qle (rowB 0) ey.1 && qle (rowB 1) ey.2.1 && qle (rowB 2) ey.2.2.1 && qle (rowB 3) ey.2.2.2

def m9_checkCorners (c : M9CertZ) (ph : ZQ2) (ey : ZV4) : Bool :=
  let dx_lo := qsubR c.x0 c.uc.1
  let dx_hi := qsubR c.x1 c.uc.1
  let dy_lo := qsubR c.y0 c.uc.2
  let dy_hi := qsubR c.y1 c.uc.2
  let chkJ (j : Fin 3) : Bool :=
    let dc := m9_zDiffZ c c.sa c.sb c.sc j
    let ddc := m9_zDiffZ c c.da c.db c.dc j
    let yb := imNegZR (lLeftZR c.c00 c.c01 c.c10 c.c11 (zq4MulPhR ph dc))
    let vx := imNegZR (lLeftZR c.c00 c.c01 c.c10 c.c11 (zq4MulPhR ph ddc))
    let vy := imNegZR (lLeftZR c.c00 c.c01 c.c10 c.c11 (zq4MulPhR (zqMulR ((0, 1), (1, 1)) ph) ddc))
    let chkCorner (dx dy : ZQ) : Bool :=
      let y0 := qaddR yb.1 (qaddR (qmulR dx vx.1) (qmulR dy vy.1))
      let y1 := qaddR yb.2.1 (qaddR (qmulR dx vx.2.1) (qmulR dy vy.2.1))
      let y2 := qaddR yb.2.2.1 (qaddR (qmulR dx vx.2.2.1) (qmulR dy vy.2.2.1))
      let y3 := qaddR yb.2.2.2 (qaddR (qmulR dx vx.2.2.2) (qmulR dy vy.2.2.2))
      let sp := qaddR (qsq (qaddR (qabs y1) ey.2.1))
        (qaddR (qsq (qaddR (qabs y2) ey.2.2.1)) (qsq (qaddR (qabs y3) ey.2.2.2)))
      qlt ey.1 y0 && qlt sp (qsq (qsubR y0 ey.1))
    chkCorner dx_lo dy_lo && chkCorner dx_lo dy_hi && chkCorner dx_hi dy_lo && chkCorner dx_hi dy_hi
  chkJ 0 && chkJ 1 && chkJ 2

def M9CertOK (c : M9CertZ) (phLo : ZQ2) (epsLo : ZQ) (phHi : ZQ2) (epsHi : ZQ) (checkHi : Bool) :
    Prop :=
  m9_checkPos c = true ∧
  m9_checkAlg c = true ∧
  m9_checkA c = true ∧
  m9_checkErrY c epsLo (c.ey00, c.ey01, c.ey02, c.ey03) = true ∧
  m9_checkCorners c phLo (c.ey00, c.ey01, c.ey02, c.ey03) = true ∧
  (checkHi = true →
    m9_checkErrY c epsHi (c.eyB0, c.eyB1, c.eyB2, c.eyB3) = true ∧
    m9_checkCorners c phHi (c.eyB0, c.eyB1, c.eyB2, c.eyB3) = true)

end QFT
