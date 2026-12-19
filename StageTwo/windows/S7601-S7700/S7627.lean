import Direct300.Schedule

namespace Direct300.S7627

def slice : Slice := ⟨26369672050, 26372973892, 88795576451, 88807220402, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206366 := by decide +kernel

def plan : Schedule 26369672050 26372973892 88795576451 88807220402 :=
  .leaf slice bounds.1

end Direct300.S7627
