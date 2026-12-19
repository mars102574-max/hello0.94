import Direct300.Schedule

namespace Direct300.S4790

def slice : Slice := ⟨16914570599, 16917939956, 55761691987, 55773335937, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210585 := by decide +kernel

def plan : Schedule 16914570599 16917939956 55761691987 55773335937 :=
  .leaf slice bounds.1

end Direct300.S4790
