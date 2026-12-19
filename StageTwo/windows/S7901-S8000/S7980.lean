import Direct300.Schedule

namespace Direct300.S7980

def slice : Slice := ⟨27534081702, 27537377117, 92905890593, 92917534543, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205964 := by decide +kernel

def plan : Schedule 27534081702 27537377117 92905890593 92917534543 :=
  .leaf slice bounds.1

end Direct300.S7980
