import Direct300.Schedule

namespace Direct300.S7410

def slice : Slice := ⟨25652726608, 25656032562, 86268839430, 86280483382, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206623 := by decide +kernel

def plan : Schedule 25652726608 25656032562 86268839430 86280483382 :=
  .leaf slice bounds.1

end Direct300.S7410
