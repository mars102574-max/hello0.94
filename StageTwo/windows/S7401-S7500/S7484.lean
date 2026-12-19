import Direct300.Schedule

namespace Direct300.S7484

def slice : Slice := ⟨25897315357, 25900619893, 87130491689, 87142135636, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206534 := by decide +kernel

def plan : Schedule 25897315357 25900619893 87130491689 87142135636 :=
  .leaf slice bounds.1

end Direct300.S7484
