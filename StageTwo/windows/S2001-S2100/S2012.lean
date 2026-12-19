import Direct300.Schedule

namespace Direct300.S2012

def slice : Slice := ⟨7397174760, 7400677834, 23412299947, 23423944954, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 218943 := by decide +kernel

def plan : Schedule 7397174760 7400677834 23412299947 23423944954 :=
  .leaf slice bounds.1

end Direct300.S2012
