import windows.«S7101-S7200».S7101
import windows.«S7101-S7200».S7102
import windows.«S7101-S7200».S7103
import windows.«S7101-S7200».S7104
import windows.«S7101-S7200».S7105
import windows.«S7101-S7200».S7106
import windows.«S7101-S7200».S7107
import windows.«S7101-S7200».S7108
import windows.«S7101-S7200».S7109
import windows.«S7101-S7200».S7110
import windows.«S7101-S7200».S7111
import windows.«S7101-S7200».S7112
import windows.«S7101-S7200».S7113
import windows.«S7101-S7200».S7114
import windows.«S7101-S7200».S7115
import windows.«S7101-S7200».S7116
import windows.«S7101-S7200».S7117
import windows.«S7101-S7200».S7118
import windows.«S7101-S7200».S7119
import windows.«S7101-S7200».S7120
import windows.«S7101-S7200».S7121
import windows.«S7101-S7200».S7122
import windows.«S7101-S7200».S7123
import windows.«S7101-S7200».S7124
import windows.«S7101-S7200».S7125
import windows.«S7101-S7200».S7126
import windows.«S7101-S7200».S7127
import windows.«S7101-S7200».S7128
import windows.«S7101-S7200».S7129
import windows.«S7101-S7200».S7130
import windows.«S7101-S7200».S7131
import windows.«S7101-S7200».S7132
import windows.«S7101-S7200».S7133
import windows.«S7101-S7200».S7134
import windows.«S7101-S7200».S7135
import windows.«S7101-S7200».S7136
import windows.«S7101-S7200».S7137
import windows.«S7101-S7200».S7138
import windows.«S7101-S7200».S7139
import windows.«S7101-S7200».S7140
import windows.«S7101-S7200».S7141
import windows.«S7101-S7200».S7142
import windows.«S7101-S7200».S7143
import windows.«S7101-S7200».S7144
import windows.«S7101-S7200».S7145
import windows.«S7101-S7200».S7146
import windows.«S7101-S7200».S7147
import windows.«S7101-S7200».S7148
import windows.«S7101-S7200».S7149
import windows.«S7101-S7200».S7150
import windows.«S7101-S7200».S7151
import windows.«S7101-S7200».S7152
import windows.«S7101-S7200».S7153
import windows.«S7101-S7200».S7154
import windows.«S7101-S7200».S7155
import windows.«S7101-S7200».S7156
import windows.«S7101-S7200».S7157
import windows.«S7101-S7200».S7158
import windows.«S7101-S7200».S7159
import windows.«S7101-S7200».S7160
import windows.«S7101-S7200».S7161
import windows.«S7101-S7200».S7162
import windows.«S7101-S7200».S7163
import windows.«S7101-S7200».S7164
import windows.«S7101-S7200».S7165
import windows.«S7101-S7200».S7166
import windows.«S7101-S7200».S7167
import windows.«S7101-S7200».S7168
import windows.«S7101-S7200».S7169
import windows.«S7101-S7200».S7170
import windows.«S7101-S7200».S7171
import windows.«S7101-S7200».S7172
import windows.«S7101-S7200».S7173
import windows.«S7101-S7200».S7174
import windows.«S7101-S7200».S7175
import windows.«S7101-S7200».S7176
import windows.«S7101-S7200».S7177
import windows.«S7101-S7200».S7178
import windows.«S7101-S7200».S7179
import windows.«S7101-S7200».S7180
import windows.«S7101-S7200».S7181
import windows.«S7101-S7200».S7182
import windows.«S7101-S7200».S7183
import windows.«S7101-S7200».S7184
import windows.«S7101-S7200».S7185
import windows.«S7101-S7200».S7186
import windows.«S7101-S7200».S7187
import windows.«S7101-S7200».S7188
import windows.«S7101-S7200».S7189
import windows.«S7101-S7200».S7190
import windows.«S7101-S7200».S7191
import windows.«S7101-S7200».S7192
import windows.«S7101-S7200».S7193
import windows.«S7101-S7200».S7194
import windows.«S7101-S7200».S7195
import windows.«S7101-S7200».S7196
import windows.«S7101-S7200».S7197
import windows.«S7101-S7200».S7198
import windows.«S7101-S7200».S7199
import windows.«S7101-S7200».S7200

namespace Direct300.Proof.G72
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def block19 : Solved Direct300.G72.b19 :=
  (Solved.join
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7101.solved
              (Solved.join S7102.solved S7103.solved))
            (Solved.join
              S7104.solved
              (Solved.join S7105.solved S7106.solved)))
          (Solved.join
            (Solved.join
              S7107.solved
              (Solved.join S7108.solved S7109.solved))
            (Solved.join
              S7110.solved
              (Solved.join S7111.solved S7112.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7113.solved
              (Solved.join S7114.solved S7115.solved))
            (Solved.join
              S7116.solved
              (Solved.join S7117.solved S7118.solved)))
          (Solved.join
            (Solved.join
              S7119.solved
              (Solved.join S7120.solved S7121.solved))
            (Solved.join
              (Solved.join S7122.solved S7123.solved)
              (Solved.join S7124.solved S7125.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7126.solved
              (Solved.join S7127.solved S7128.solved))
            (Solved.join
              S7129.solved
              (Solved.join S7130.solved S7131.solved)))
          (Solved.join
            (Solved.join
              S7132.solved
              (Solved.join S7133.solved S7134.solved))
            (Solved.join
              S7135.solved
              (Solved.join S7136.solved S7137.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7138.solved
              (Solved.join S7139.solved S7140.solved))
            (Solved.join
              S7141.solved
              (Solved.join S7142.solved S7143.solved)))
          (Solved.join
            (Solved.join
              S7144.solved
              (Solved.join S7145.solved S7146.solved))
            (Solved.join
              (Solved.join S7147.solved S7148.solved)
              (Solved.join S7149.solved S7150.solved))))))
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7151.solved
              (Solved.join S7152.solved S7153.solved))
            (Solved.join
              S7154.solved
              (Solved.join S7155.solved S7156.solved)))
          (Solved.join
            (Solved.join
              S7157.solved
              (Solved.join S7158.solved S7159.solved))
            (Solved.join
              S7160.solved
              (Solved.join S7161.solved S7162.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7163.solved
              (Solved.join S7164.solved S7165.solved))
            (Solved.join
              S7166.solved
              (Solved.join S7167.solved S7168.solved)))
          (Solved.join
            (Solved.join
              S7169.solved
              (Solved.join S7170.solved S7171.solved))
            (Solved.join
              (Solved.join S7172.solved S7173.solved)
              (Solved.join S7174.solved S7175.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7176.solved
              (Solved.join S7177.solved S7178.solved))
            (Solved.join
              S7179.solved
              (Solved.join S7180.solved S7181.solved)))
          (Solved.join
            (Solved.join
              S7182.solved
              (Solved.join S7183.solved S7184.solved))
            (Solved.join
              S7185.solved
              (Solved.join S7186.solved S7187.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7188.solved
              (Solved.join S7189.solved S7190.solved))
            (Solved.join
              S7191.solved
              (Solved.join S7192.solved S7193.solved)))
          (Solved.join
            (Solved.join
              S7194.solved
              (Solved.join S7195.solved S7196.solved))
            (Solved.join
              (Solved.join S7197.solved S7198.solved)
              (Solved.join S7199.solved S7200.solved)))))))

def block19_pages : Pages block19.rows :=
  (Pages.join
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S7101.body_pages
              (Pages.join S7102.body_pages S7103.body_pages))
            (Pages.join
              S7104.body_pages
              (Pages.join S7105.body_pages S7106.body_pages)))
          (Pages.join
            (Pages.join
              S7107.body_pages
              (Pages.join S7108.body_pages S7109.body_pages))
            (Pages.join
              S7110.body_pages
              (Pages.join S7111.body_pages S7112.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S7113.body_pages
              (Pages.join S7114.body_pages S7115.body_pages))
            (Pages.join
              S7116.body_pages
              (Pages.join S7117.body_pages S7118.body_pages)))
          (Pages.join
            (Pages.join
              S7119.body_pages
              (Pages.join S7120.body_pages S7121.body_pages))
            (Pages.join
              (Pages.join S7122.body_pages S7123.body_pages)
              (Pages.join S7124.body_pages S7125.body_pages)))))
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S7126.body_pages
              (Pages.join S7127.body_pages S7128.body_pages))
            (Pages.join
              S7129.body_pages
              (Pages.join S7130.body_pages S7131.body_pages)))
          (Pages.join
            (Pages.join
              S7132.body_pages
              (Pages.join S7133.body_pages S7134.body_pages))
            (Pages.join
              S7135.body_pages
              (Pages.join S7136.body_pages S7137.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S7138.body_pages
              (Pages.join S7139.body_pages S7140.body_pages))
            (Pages.join
              S7141.body_pages
              (Pages.join S7142.body_pages S7143.body_pages)))
          (Pages.join
            (Pages.join
              S7144.body_pages
              (Pages.join S7145.body_pages S7146.body_pages))
            (Pages.join
              (Pages.join S7147.body_pages S7148.body_pages)
              (Pages.join S7149.body_pages S7150.body_pages))))))
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S7151.body_pages
              (Pages.join S7152.body_pages S7153.body_pages))
            (Pages.join
              S7154.body_pages
              (Pages.join S7155.body_pages S7156.body_pages)))
          (Pages.join
            (Pages.join
              S7157.body_pages
              (Pages.join S7158.body_pages S7159.body_pages))
            (Pages.join
              S7160.body_pages
              (Pages.join S7161.body_pages S7162.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S7163.body_pages
              (Pages.join S7164.body_pages S7165.body_pages))
            (Pages.join
              S7166.body_pages
              (Pages.join S7167.body_pages S7168.body_pages)))
          (Pages.join
            (Pages.join
              S7169.body_pages
              (Pages.join S7170.body_pages S7171.body_pages))
            (Pages.join
              (Pages.join S7172.body_pages S7173.body_pages)
              (Pages.join S7174.body_pages S7175.body_pages)))))
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S7176.body_pages
              (Pages.join S7177.body_pages S7178.body_pages))
            (Pages.join
              S7179.body_pages
              (Pages.join S7180.body_pages S7181.body_pages)))
          (Pages.join
            (Pages.join
              S7182.body_pages
              (Pages.join S7183.body_pages S7184.body_pages))
            (Pages.join
              S7185.body_pages
              (Pages.join S7186.body_pages S7187.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S7188.body_pages
              (Pages.join S7189.body_pages S7190.body_pages))
            (Pages.join
              S7191.body_pages
              (Pages.join S7192.body_pages S7193.body_pages)))
          (Pages.join
            (Pages.join
              S7194.body_pages
              (Pages.join S7195.body_pages S7196.body_pages))
            (Pages.join
              (Pages.join S7197.body_pages S7198.body_pages)
              (Pages.join S7199.body_pages S7200.body_pages)))))))

end Direct300.Proof.G72
