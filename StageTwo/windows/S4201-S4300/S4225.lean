import Direct300.Schedule

namespace Direct300.S4225

def slice : Slice := ⟨15005671577, 15009059926, 49182705808, 49194350821, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 211772 := by decide +kernel

def plan : Schedule 15005671577 15009059926 49182705808 49194350821 :=
  .leaf slice bounds.1

end Direct300.S4225
