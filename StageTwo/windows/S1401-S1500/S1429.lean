import Direct300.Schedule

namespace Direct300.S1429

def slice : Slice := ⟨5339676006, 5343234595, 16623259447, 16634904457, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 222412 := by decide +kernel

def plan : Schedule 5339676006 5343234595 16623259447 16634904457 :=
  .leaf slice bounds.1

end Direct300.S1429
