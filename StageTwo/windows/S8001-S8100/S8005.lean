import Direct300.Schedule

namespace Direct300.S8005

def slice : Slice := ⟨27616461755, 27619756726, 93196989328, 93208633276, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205936 := by decide +kernel

def plan : Schedule 27616461755 27619756726 93196989328 93208633276 :=
  .leaf slice bounds.1

end Direct300.S8005
