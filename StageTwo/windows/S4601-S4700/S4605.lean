import Direct300.Schedule

namespace Direct300.S4605

def slice : Slice := ⟨16290700133, 16294075332, 53607561347, 53619205299, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210950 := by decide +kernel

def plan : Schedule 16290700133 16294075332 53607561347 53619205299 :=
  .leaf slice bounds.1

end Direct300.S4605
