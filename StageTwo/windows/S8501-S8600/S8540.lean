import Direct300.Schedule

namespace Direct300.S8540

def slice : Slice := ⟨29376801608, 29380087435, 99426502261, 99438146207, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 205365 := by decide +kernel

def plan : Schedule 29376801608 29380087435 99426502261 99438146207 :=
  .leaf slice bounds.1

end Direct300.S8540
