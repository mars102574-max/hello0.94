import Direct300.Cuts
import Direct300.Certification

namespace Direct300
open Psi094.Shard
set_option autoImplicit false

/-- The 250,000,000 prefix is used for both the 14th and 15th powers of ten. -/
structure Rows where
  r11 : Psi094.Shard.Data
  r12 : Psi094.Shard.Data
  r13 : Psi094.Shard.Data
  r15 : Psi094.Shard.Data
  r16 : Psi094.Shard.Data
  r17 : Psi094.Shard.Data
  r18 : Psi094.Shard.Data
  r19 : Psi094.Shard.Data

structure Results (v : Rows) : Prop where
  b11 : Certified band11 v.r11
  b12 : Certified band12 v.r12
  b13 : Certified band13 v.r13
  b15 : Certified band15 v.r15
  b16 : Certified band16 v.r16
  b17 : Certified band17 v.r17
  b18 : Certified band18 v.r18
  b19 : Certified band19 v.r19

variable {v : Rows}

def Rows.p11 (v : Rows) := v.r11
theorem Results.p11 (h : Results v) : Checked 16384 5766770 17905 11683488 v.p11 :=
  h.b11.checked

def Rows.p12 (v : Rows) := v.p11 ++ v.r12
theorem Results.p12 (h : Results v) : Checked 16384 16000000 17905 35014654 v.p12 :=
  h.p11.append h.b12.checked

def Rows.p13 (v : Rows) := v.p12 ++ v.r13
theorem Results.p13 (h : Results v) : Checked 16384 27000000 17905 61335722 v.p13 :=
  h.p12.append h.b13.checked

def Rows.p15 (v : Rows) := v.p13 ++ v.r15
theorem Results.p15 (h : Results v) : Checked 16384 250000000 17905 656478109 v.p15 :=
  h.p13.append h.b15.checked

def Rows.p16 (v : Rows) := v.p15 ++ v.r16
theorem Results.p16 (h : Results v) : Checked 16384 1600000000 17905 4674162293 v.p16 :=
  h.p15.append h.b16.checked

def Rows.p17 (v : Rows) := v.p16 ++ v.r17
theorem Results.p17 (h : Results v) : Checked 16384 4500000000 17905 13886682231 v.p17 :=
  h.p16.append h.b17.checked

def Rows.p18 (v : Rows) := v.p17 ++ v.r18
theorem Results.p18 (h : Results v) : Checked 16384 15500000000 17905 50882877185 v.p18 :=
  h.p17.append h.b18.checked

def Rows.p19 (v : Rows) := v.p18 ++ v.r19
theorem Results.p19 (h : Results v) : Checked 16384 32200000000 17905 109451942696 v.p19 :=
  h.p18.append h.b19.checked

theorem Results.certificate (h : Results v) : Certified full v.p19 :=
  ((((((h.b11.join h.b12).join h.b13).join h.b15).join h.b16).join h.b17).join h.b18).join h.b19

theorem Results.complete (h : Results v) : Fine.Sealed 16384 32200000000 109451924791 v.p19 :=
  h.certificate.complete

end Direct300
