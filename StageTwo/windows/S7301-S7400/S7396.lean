import Direct300.Schedule

namespace Direct300.S7396

def slice : Slice := ⟨25606441236, 25609747460, 86105824138, 86117468090, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206639 := by decide +kernel

def plan : Schedule 25606441236 25609747460 86105824138 86117468090 :=
  .leaf slice bounds.1

end Direct300.S7396
