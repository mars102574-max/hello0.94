import Direct300.Schedule

namespace Direct300.S9335

def slice : Slice := ⟨31983992420, 31987265748, 108683442037, 108695085987, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204583 := by decide +kernel

def plan : Schedule 31983992420 31987265748 108683442037 108695085987 :=
  .leaf slice bounds.1

end Direct300.S9335
