import Direct300.Schedule

namespace Direct300.S2386

def slice : Slice := ⟨8702126754, 8705602796, 27767533471, 27779178480, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217253 := by decide +kernel

def plan : Schedule 8702126754 8705602796 27767533471 27779178480 :=
  .leaf slice bounds.1

end Direct300.S2386
