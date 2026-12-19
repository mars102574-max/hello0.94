import Direct300.Schedule

namespace Direct300.S2643

def slice : Slice := ⟨9593380215, 9596840232, 30760300896, 30771945903, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 216252 := by decide +kernel

def plan : Schedule 9593380215 9596840232 30760300896 30771945903 :=
  .leaf slice bounds.1

end Direct300.S2643
