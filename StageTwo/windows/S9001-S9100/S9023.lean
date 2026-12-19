import Direct300.Schedule

namespace Direct300.S9023

def slice : Slice := ⟨30961973262, 30965251352, 105050529824, 105062173771, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204881 := by decide +kernel

def plan : Schedule 30961973262 30965251352 105050529824 105062173771 :=
  .leaf slice bounds.1

end Direct300.S9023
