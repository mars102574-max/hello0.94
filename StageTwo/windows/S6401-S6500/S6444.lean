import Direct300.Schedule

namespace Direct300.S6444

def slice : Slice := ⟨22449728936, 22453054932, 75020784307, 75032428252, 11643945⟩

theorem bounds : slice.Valid ∧ slice.pages = 207875 := by decide +kernel

def plan : Schedule 22449728936 22453054932 75020784307 75032428252 :=
  .leaf slice bounds.1

end Direct300.S6444
