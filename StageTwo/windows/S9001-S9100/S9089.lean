import Direct300.Schedule

namespace Direct300.S9089

def slice : Slice := ⟨31178293989, 31181571058, 105819030483, 105830674433, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204817 := by decide +kernel

def plan : Schedule 31178293989 31181571058 105819030483 105830674433 :=
  .leaf slice bounds.1

end Direct300.S9089
