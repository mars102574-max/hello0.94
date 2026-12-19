import Direct300.Schedule

namespace Direct300.S9155

def slice : Slice := ⟨31394547509, 31397823563, 106587531144, 106599175092, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204754 := by decide +kernel

def plan : Schedule 31394547509 31397823563 106587531144 106599175092 :=
  .leaf slice bounds.1

end Direct300.S9155
