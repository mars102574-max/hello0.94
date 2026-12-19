import Direct300.Schedule

namespace Direct300.S4655

def slice : Slice := ⟨16459420687, 16462794282, 54189758818, 54201402768, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210850 := by decide +kernel

def plan : Schedule 16459420687 16462794282 54189758818 54201402768 :=
  .leaf slice bounds.1

end Direct300.S4655
