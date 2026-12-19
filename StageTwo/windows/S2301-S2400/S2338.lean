import Direct300.Schedule

namespace Direct300.S2338

def slice : Slice := ⟨8535198596, 8538677839, 27208573018, 27220218027, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217453 := by decide +kernel

def plan : Schedule 8535198596 8538677839 27208573018 27220218027 :=
  .leaf slice bounds.1

end Direct300.S2338
