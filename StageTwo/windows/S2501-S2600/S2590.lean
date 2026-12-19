import Direct300.Schedule

namespace Direct300.S2590

def slice : Slice := ⟨9409914230, 9413377410, 30143115393, 30154760406, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 216449 := by decide +kernel

def plan : Schedule 9409914230 9413377410 30143115393 30154760406 :=
  .leaf slice bounds.1

end Direct300.S2590
