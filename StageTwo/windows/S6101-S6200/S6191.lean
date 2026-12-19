import Direct300.Schedule

namespace Direct300.S6191

def slice : Slice := ⟨21607521563, 21610853351, 72074865107, 72086509056, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208237 := by decide +kernel

def plan : Schedule 21607521563 21610853351 72074865107 72086509056 :=
  .leaf slice bounds.1

end Direct300.S6191
