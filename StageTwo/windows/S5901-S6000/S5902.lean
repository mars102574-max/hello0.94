import Direct300.Schedule

namespace Direct300.S5902

def slice : Slice := ⟨20643637481, 20646976207, 68709763726, 68721407675, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208671 := by decide +kernel

def plan : Schedule 20643637481 20646976207 68709763726 68721407675 :=
  .leaf slice bounds.1

end Direct300.S5902
