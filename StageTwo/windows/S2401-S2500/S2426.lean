import Direct300.Schedule

namespace Direct300.S2426

def slice : Slice := ⟨8841117302, 8844590730, 28233333847, 28244978858, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 217090 := by decide +kernel

def plan : Schedule 8841117302 8844590730 28233333847 28244978858 :=
  .leaf slice bounds.1

end Direct300.S2426
