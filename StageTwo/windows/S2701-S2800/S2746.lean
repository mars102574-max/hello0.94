import Direct300.Schedule

namespace Direct300.S2746

def slice : Slice := ⟨9949456352, 9952910418, 31959736866, 31971381876, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215880 := by decide +kernel

def plan : Schedule 9949456352 9952910418 31959736866 31971381876 :=
  .leaf slice bounds.1

end Direct300.S2746
