import Direct300.Schedule

namespace Direct300.S2011

def slice : Slice := ⟨7393671605, 7397174760, 23400654934, 23412299947, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 218948 := by decide +kernel

def plan : Schedule 7393671605 7397174760 23400654934 23412299947 :=
  .leaf slice bounds.1

end Direct300.S2011
