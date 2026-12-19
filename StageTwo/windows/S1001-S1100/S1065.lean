import Direct300.Schedule

namespace Direct300.S1065

def slice : Slice := ⟨4036387180, 4039990806, 12386158153, 12397790120, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 225227 := by decide +kernel

def plan : Schedule 4036387180 4039990806 12386158153 12397790120 :=
  .leaf slice bounds.1

end Direct300.S1065
