import Direct300.Schedule

namespace Direct300.S7935

def slice : Slice := ⟨27385769600, 27389065817, 92381912870, 92393556820, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206014 := by decide +kernel

def plan : Schedule 27385769600 27389065817 92381912870 92393556820 :=
  .leaf slice bounds.1

end Direct300.S7935
