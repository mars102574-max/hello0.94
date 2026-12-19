import Direct300.Schedule

namespace Direct300.S2747

def slice : Slice := ⟨9952910418, 9956364427, 31971381876, 31983026884, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215876 := by decide +kernel

def plan : Schedule 9952910418 9956364427 31971381876 31983026884 :=
  .leaf slice bounds.1

end Direct300.S2747
