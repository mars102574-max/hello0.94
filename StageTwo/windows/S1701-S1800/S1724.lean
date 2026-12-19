import Direct300.Schedule

namespace Direct300.S1724

def slice : Slice := ⟨6384798395, 6388326322, 20058537231, 20070182239, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 220496 := by decide +kernel

def plan : Schedule 6384798395 6388326322 20058537231 20070182239 :=
  .leaf slice bounds.1

end Direct300.S1724
