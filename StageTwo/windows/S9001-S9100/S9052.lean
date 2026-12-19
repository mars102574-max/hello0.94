import Direct300.Schedule

namespace Direct300.S9052

def slice : Slice := ⟨31057031590, 31060309230, 105388204356, 105399848303, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204853 := by decide +kernel

def plan : Schedule 31057031590 31060309230 105388204356 105399848303 :=
  .leaf slice bounds.1

end Direct300.S9052
