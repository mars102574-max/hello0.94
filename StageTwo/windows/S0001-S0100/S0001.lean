import Direct300.Schedule

namespace Direct300.S0001

def slice : Slice := ⟨16384, 5766770, 17905, 11683488, 11665583⟩

theorem bounds : slice.Valid ∧ slice.pages = 359400 := by decide +kernel

def plan : Schedule 16384 5766770 17905 11683488 :=
  .leaf slice bounds.1

end Direct300.S0001
