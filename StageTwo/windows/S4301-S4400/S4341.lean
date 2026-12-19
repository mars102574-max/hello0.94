import Direct300.Schedule

namespace Direct300.S4341

def slice : Slice := ⟨15398485967, 15401870265, 50533526905, 50545171912, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 211519 := by decide +kernel

def plan : Schedule 15398485967 15401870265 50533526905 50545171912 :=
  .leaf slice bounds.1

end Direct300.S4341
