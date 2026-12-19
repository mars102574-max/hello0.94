import Direct300.Schedule

namespace Direct300.S5192

def slice : Slice := ⟨18266633537, 18269991005, 60442559648, 60454203598, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209842 := by decide +kernel

def plan : Schedule 18266633537 18269991005 60442559648 60454203598 :=
  .leaf slice bounds.1

end Direct300.S5192
