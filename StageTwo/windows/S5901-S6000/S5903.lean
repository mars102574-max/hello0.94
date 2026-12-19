import Direct300.Schedule

namespace Direct300.S5903

def slice : Slice := ⟨20646976207, 20650314909, 68721407675, 68733051627, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208669 := by decide +kernel

def plan : Schedule 20646976207 20650314909 68721407675 68733051627 :=
  .leaf slice bounds.1

end Direct300.S5903
