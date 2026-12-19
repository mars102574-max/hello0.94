import Direct300.Schedule

namespace Direct300.S1296

def slice : Slice := ⟨4865319411, 4868894169, 15074473194, 15086118203, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 223423 := by decide +kernel

def plan : Schedule 4865319411 4868894169 15074473194 15086118203 :=
  .leaf slice bounds.1

end Direct300.S1296
