import Direct300.Schedule

namespace Direct300.S4084

def slice : Slice := ⟨14527555447, 14530948884, 47540759479, 47552404492, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 212090 := by decide +kernel

def plan : Schedule 14527555447 14530948884 47540759479 47552404492 :=
  .leaf slice bounds.1

end Direct300.S4084
