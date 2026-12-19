import Direct300.Schedule

namespace Direct300.S5550

def slice : Slice := ⟨19466840947, 19470188639, 64611093535, 64622737484, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209231 := by decide +kernel

def plan : Schedule 19466840947 19470188639 64611093535 64622737484 :=
  .leaf slice bounds.1

end Direct300.S5550
