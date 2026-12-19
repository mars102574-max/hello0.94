import Direct300.Schedule

namespace Direct300.S9136

def slice : Slice := ⟨31332299566, 31335575912, 106366296105, 106377940057, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204772 := by decide +kernel

def plan : Schedule 31332299566 31335575912 106366296105 106377940057 :=
  .leaf slice bounds.1

end Direct300.S9136
