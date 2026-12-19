import Direct300.Schedule

namespace Direct300.S6993

def slice : Slice := ⟨24272431024, 24275745260, 81413312529, 81424956479, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207140 := by decide +kernel

def plan : Schedule 24272431024 24275745260 81413312529 81424956479 :=
  .leaf slice bounds.1

end Direct300.S6993
