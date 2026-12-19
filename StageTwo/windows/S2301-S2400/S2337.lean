import Direct300.Schedule

namespace Direct300.S2337

def slice : Slice := ⟨8531719286, 8535198596, 27196928009, 27208573018, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217457 := by decide +kernel

def plan : Schedule 8531719286 8535198596 27196928009 27208573018 :=
  .leaf slice bounds.1

end Direct300.S2337
