import Direct300.Schedule

namespace Direct300.S8402

def slice : Slice := ⟨28923198132, 28926486258, 97819637240, 97831281192, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205508 := by decide +kernel

def plan : Schedule 28923198132 28926486258 97819637240 97831281192 :=
  .leaf slice bounds.1

end Direct300.S8402
