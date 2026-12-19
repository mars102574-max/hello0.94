import Direct300.Schedule

namespace Direct300.S0057

def slice : Slice := ⟨250000000, 254110826, 656478109, 667932386, 11454277⟩

theorem bounds : slice.Valid ∧ slice.pages = 256927 := by decide +kernel

def plan : Schedule 250000000 254110826 656478109 667932386 :=
  .leaf slice bounds.1

end Direct300.S0057
