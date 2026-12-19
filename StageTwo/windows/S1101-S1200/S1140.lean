import Direct300.Schedule

namespace Direct300.S1140

def slice : Slice := ⟨4306229975, 4309822145, 13258555874, 13270187844, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 224511 := by decide +kernel

def plan : Schedule 4306229975 4309822145 13258555874 13270187844 :=
  .leaf slice bounds.1

end Direct300.S1140
