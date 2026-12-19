import Direct300.Schedule

namespace Direct300.S8644

def slice : Slice := ⟨29718439681, 29721723804, 100637472997, 100649116949, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205258 := by decide +kernel

def plan : Schedule 29718439681 29721723804 100637472997 100649116949 :=
  .leaf slice bounds.1

end Direct300.S8644
