import Direct300.Schedule

namespace Direct300.S0228

def slice : Slice := ⟨932914698, 936807964, 2645275963, 2656936227, 11660264⟩

theorem bounds : slice.Valid ∧ slice.pages = 243330 := by decide +kernel

def plan : Schedule 932914698 936807964 2645275963 2656936227 :=
  .leaf slice bounds.1

end Direct300.S0228
