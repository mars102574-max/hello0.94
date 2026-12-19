import Direct300.Schedule

namespace Direct300.S2559

def slice : Slice := ⟨9302525626, 9305990687, 29782120103, 29793765111, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 216567 := by decide +kernel

def plan : Schedule 9302525626 9305990687 29782120103 29793765111 :=
  .leaf slice bounds.1

end Direct300.S2559
