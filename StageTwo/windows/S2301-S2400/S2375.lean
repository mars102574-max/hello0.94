import Direct300.Schedule

namespace Direct300.S2375

def slice : Slice := ⟨8663885930, 8667362700, 27639438366, 27651083378, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 217299 := by decide +kernel

def plan : Schedule 8663885930 8667362700 27639438366 27651083378 :=
  .leaf slice bounds.1

end Direct300.S2375
