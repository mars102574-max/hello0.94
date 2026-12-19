import Direct300.Schedule

namespace Direct300.S8645

def slice : Slice := ⟨29721723804, 29725007910, 100649116949, 100660760897, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205257 := by decide +kernel

def plan : Schedule 29721723804 29725007910 100649116949 100660760897 :=
  .leaf slice bounds.1

end Direct300.S8645
